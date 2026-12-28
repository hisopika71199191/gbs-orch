"""Two-Tier Noise Calibration: Pooled Empirical-Bayes Shrinkage & Split-Conformal Control.

Implements Section 4.1, Proposition 1, and Appendix D:
- Ledoit-Wolf shrinkage covariance estimator (from residuals or pairwise half-differences)
- Confidence-band variance multipliers psi(kappa) calibrated on consistent folds
- Exact chi-square, Hsu-Kakade-Zhang sub-Gaussian, F-adjusted, and split-conformal thresholds
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

import numpy as np
from scipy import stats


def ledoit_wolf_shrinkage(
    residuals: np.ndarray,
    eps_reg: float = 1e-4,
) -> Tuple[np.ndarray, float]:
    """Closed-form Ledoit-Wolf shrinkage covariance toward scaled identity (Appendix D).

    Args:
        residuals: Array of shape (M, d) containing zero-mean extraction residuals
            (or pairwise half-differences (x^(1) - x^(2)) / sqrt(2)).
        eps_reg: Small diagonal ridge guaranteeing strict positive definiteness.

    Returns:
        (Omega_pool, shrinkage_intensity)
    """
    R = np.atleast_2d(np.asarray(residuals, dtype=float))
    M, d = R.shape
    if M == 0:
        return np.eye(d, dtype=float), 1.0

    S = (R.T @ R) / float(M)
    S = 0.5 * (S + S.T)
    v_bar = float(np.trace(S)) / float(d)
    target = v_bar * np.eye(d, dtype=float)

    # Ledoit & Wolf (2004) oracle-approximating shrinkage intensity
    delta_sq = float(np.sum((S - target) ** 2))
    if delta_sq <= 1e-15 or M <= 1:
        lam = 1.0
    else:
        # Estimate E[||r r^T - S||_F^2] / M^2
        norms_sq = np.sum(R ** 2, axis=1)
        term1 = float(np.sum(norms_sq ** 2)) / float(M)
        term2 = float(np.sum(S ** 2))
        beta_sq = max(0.0, (term1 - term2) / float(M))
        lam = float(np.clip(beta_sq / delta_sq, 0.0, 1.0))

    Omega = (1.0 - lam) * S + lam * target + eps_reg * np.eye(d, dtype=float)
    return 0.5 * (Omega + Omega.T), lam


def chi2_threshold(q_tilde: int, alpha: float = 0.05) -> float:
    """Exact Gaussian null quantile chi^2_{q_tilde, 1-alpha} (Proposition 1.1)."""
    if q_tilde <= 0:
        return 0.0
    return float(stats.chi2.ppf(1.0 - alpha, df=q_tilde))


def subgaussian_threshold(q_tilde: int, alpha: float = 0.05, sigma: float = 1.0) -> float:
    """Hsu-Kakade-Zhang finite-sample sub-Gaussian tail threshold (Eq. 7, Proposition 1.2)."""
    if q_tilde <= 0:
        return 0.0
    t = float(np.log(1.0 / alpha))
    return float((sigma ** 2) * (q_tilde + 2.0 * np.sqrt(q_tilde * t) + 2.0 * t))


def f_adjusted_threshold(q_tilde: int, nu: int, alpha: float = 0.05) -> float:
    """Finite-sample scalar-pooled F-adjusted threshold (Proposition 1.3)."""
    if q_tilde <= 0:
        return 0.0
    if nu <= 0:
        return chi2_threshold(q_tilde, alpha)
    return float(q_tilde * stats.f.ppf(1.0 - alpha, dfn=q_tilde, dfd=nu))


def split_conformal_quantile(scores: Sequence[float], alpha: float = 0.05) -> float:
    """Exact finite-sample split-conformal quantile (Angelopoulos & Bates, 2023)."""
    arr = np.sort(np.asarray(scores, dtype=float))
    n = len(arr)
    if n == 0:
        raise ValueError("Need at least one calibration score for split-conformal calibration.")
    k = int(np.ceil((1.0 - alpha) * (n + 1)))
    k = min(max(k, 1), n)
    return float(arr[k - 1])


@dataclass
class TwoTierCalibrator:
    """Two-tier covariance and threshold calibrator (Section 4.1)."""

    alpha: float = 0.05
    eps_reg: float = 1e-4
    borderline_low: float = 0.7
    borderline_high: float = 1.3
    pooled_covariances: Dict[Tuple[str, int], np.ndarray] = field(default_factory=dict)
    band_multipliers: Dict[str, float] = field(
        default_factory=lambda: {"high": 0.6, "medium": 1.0, "low": 2.25}
    )
    conformal_threshold: Optional[float] = None
    calibration_dof: Optional[int] = None

    def fit_pooled_covariance(
        self,
        model_family: str,
        residuals: np.ndarray,
        *,
        from_pairs: bool = False,
    ) -> np.ndarray:
        """Fit pooled Ledoit-Wolf shrinkage covariance for (model_family, dim)."""
        R = np.asarray(residuals, dtype=float)
        if from_pairs:
            # Expect shape (M, 2, d): compute pairwise half-differences (x1 - x2) / sqrt(2)
            if R.ndim != 3 or R.shape[1] != 2:
                raise ValueError("from_pairs=True expects residuals of shape (M, 2, d).")
            R = (R[:, 0, :] - R[:, 1, :]) / np.sqrt(2.0)
        R = np.atleast_2d(R)
        Omega, _ = ledoit_wolf_shrinkage(R, eps_reg=self.eps_reg)
        self.pooled_covariances[(model_family, R.shape[1])] = Omega
        self.calibration_dof = (self.calibration_dof or 0) + R.shape[0]
        return Omega

    def fit_band_multipliers(
        self,
        band_residuals: Dict[str, np.ndarray],
        model_family: str,
    ) -> Dict[str, float]:
        """Calibrate monotone multipliers psi(high) <= psi(medium) <= psi(low) on C_cal."""
        raw: Dict[str, float] = {}
        for band, res in band_residuals.items():
            R = np.atleast_2d(np.asarray(res, dtype=float))
            d = R.shape[1]
            base = self.pooled_covariances.get((model_family, d), np.eye(d))
            base_inv = np.linalg.inv(base)
            # MLE scale factor: mean(r^T base^{-1} r) / d
            maha = np.einsum("ij,jk,ik->i", R, base_inv, R)
            raw[band] = max(float(np.mean(maha) / d), 0.1)

        # Enforce monotonicity high <= medium <= low
        high = raw.get("high", self.band_multipliers["high"])
        med = max(raw.get("medium", self.band_multipliers["medium"]), high)
        low = max(raw.get("low", self.band_multipliers["low"]), med)
        self.band_multipliers = {"high": high, "medium": med, "low": low}
        return dict(self.band_multipliers)

    def get_agent_covariance(
        self,
        model_family: str,
        dim: int,
        confidence_band: str | Dict[str, str] = "medium",
        field_names: Tuple[str, ...] = (),
        n_samples: int = 1,
    ) -> np.ndarray:
        """Return calibrated Omega_v for an agent (scaled by 1/m when averaged over m samples)."""
        base = self.pooled_covariances.get((model_family, dim))
        if base is None:
            base = 0.05 * np.eye(dim, dtype=float)

        if isinstance(confidence_band, str):
            mult = self.band_multipliers.get(confidence_band.lower(), 1.0)
            cov = (mult / float(max(n_samples, 1))) * base
        else:
            # Per-field confidence band scaling: D^{1/2} base D^{1/2}
            scales = np.ones(dim, dtype=float)
            for idx in range(dim):
                fname = field_names[idx] if idx < len(field_names) else str(idx)
                bname = confidence_band.get(fname, "medium").lower()
                scales[idx] = np.sqrt(self.band_multipliers.get(bname, 1.0))
            cov = (np.outer(scales, scales) * base) / float(max(n_samples, 1))
        return 0.5 * (cov + cov.T)

    def fit_conformal_threshold(self, null_T_H1_scores: Sequence[float]) -> float:
        """Fit distribution-free split-conformal threshold tau_conf on consistent fold."""
        self.conformal_threshold = split_conformal_quantile(null_T_H1_scores, alpha=self.alpha)
        return self.conformal_threshold

    def get_threshold(
        self,
        q_tilde: int,
        mode: str = "conformal_or_chi2",
        sigma: float = 1.0,
    ) -> float:
        """Select detection threshold tau_alpha."""
        if mode == "chi2":
            return chi2_threshold(q_tilde, self.alpha)
        if mode == "subgaussian":
            return subgaussian_threshold(q_tilde, self.alpha, sigma=sigma)
        if mode == "f_adjusted":
            return f_adjusted_threshold(q_tilde, self.calibration_dof or 25, self.alpha)
        if mode == "conformal":
            if self.conformal_threshold is None:
                return chi2_threshold(q_tilde, self.alpha)
            return self.conformal_threshold
        # Default: use max(split-conformal, analytical chi2) so heavy tails are protected
        # while noiseless calibration folds cannot collapse tau below the chi2 null floor.
        chi2_q = chi2_threshold(q_tilde, self.alpha)
        if self.conformal_threshold is not None:
            return max(self.conformal_threshold, chi2_q)
        return chi2_q

    def in_borderline_band(self, T_H1: float, tau_alpha: float) -> bool:
        """Return True iff T_H1 lies in Tier-2 targeted resampling band [0.7 tau, 1.3 tau]."""
        return (self.borderline_low * tau_alpha) <= T_H1 <= (self.borderline_high * tau_alpha)
