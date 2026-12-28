"""CPU Augmented Grounded Sheaf Solver, Active-Set Cone QP, and Schur-Complement GLRT.

Implements:
- Eq. (3)-(5): Exact Cholesky solve for L_tilde_II, x_I^*, h_hat, T_H1, E_edge
- Eq. (6) & Appendix C: Active-set solver for directional inequalities with L-BFGS fallback
- Theorem 1 (Eq. 11-12): Unified leave-one-out Schur-complement GLRT for edges and agents
- Proposition 2: Grounded Laplacian spectral gap lambda_1(L_bar_II)
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Dict, List, Literal, Optional, Tuple

import numpy as np
from scipy import linalg, optimize, stats

from belief_sheaves.sheaf import AssembledSystem, CellularSheaf


@dataclass
class SolveResult:
    """Output of the augmented grounded sheaf solve."""

    x_star: np.ndarray
    x_star_by_agent: Dict[str, np.ndarray]
    h_hat: np.ndarray
    T_H1: float
    E_edge: float
    q_tilde: int
    L_tilde: np.ndarray
    L_tilde_inv: np.ndarray
    active_ineq_mask: np.ndarray
    system: AssembledSystem
    solve_time_ms: float
    # Effective stacked matrices at the optimal active set (used by GLRT)
    eff_delta_I: np.ndarray
    eff_c: np.ndarray
    eff_Sigma: np.ndarray
    eff_h: np.ndarray
    eff_block_slices: Dict[Tuple[str, str], slice] = field(default_factory=dict)


@dataclass
class GLRTScore:
    """Unified leave-one-out Schur-complement GLRT score for an edge or agent."""

    element_id: str
    element_type: Literal["edge", "agent"]
    delta_E: float
    cost: float
    score_per_cost: float
    raw_whitened_residual: float
    rank: int
    p_value: float
    surprisal_per_cost: float


def _cholesky_inv(A: np.ndarray) -> Tuple[np.ndarray, Tuple[np.ndarray, bool]]:
    """Compute Cholesky factorization and explicit inverse of SPD matrix A."""
    A_sym = 0.5 * (A + A.T)
    c_fac = linalg.cho_factor(A_sym, lower=True, check_finite=False)
    A_inv = linalg.cho_solve(c_fac, np.eye(A_sym.shape[0], dtype=float), check_finite=False)
    return 0.5 * (A_inv + A_inv.T), c_fac


def _solve_spd(A: np.ndarray, rhs: np.ndarray) -> np.ndarray:
    A_sym = 0.5 * (A + A.T)
    c_fac = linalg.cho_factor(A_sym, lower=True, check_finite=False)
    return linalg.cho_solve(c_fac, rhs, check_finite=False)


def _solve_cone_qp(
    L_eq: np.ndarray,
    rhs_eq: np.ndarray,
    ineq_A: np.ndarray,
    ineq_beta: np.ndarray,
    ineq_var: np.ndarray,
    delta_tilde_eq: np.ndarray,
    c_tilde_eq: np.ndarray,
    Sigma_tilde_eq_inv: np.ndarray,
    max_active_iters: int = 15,
) -> Tuple[np.ndarray, np.ndarray]:
    """Primal-dual active-set solver for Eq. (6) (Appendix C) with L-BFGS fallback."""
    x = _solve_spd(L_eq, rhs_eq)
    inv_var = 1.0 / ineq_var
    active = (ineq_A @ x) > ineq_beta

    for _ in range(max_active_iters):
        if np.any(active):
            A_act = ineq_A[active]
            w_act = inv_var[active]
            b_act = ineq_beta[active]
            L_curr = L_eq + (A_act.T * w_act) @ A_act
            rhs_curr = rhs_eq + A_act.T @ (w_act * b_act)
            x_next = _solve_spd(L_curr, rhs_curr)
        else:
            x_next = _solve_spd(L_eq, rhs_eq)

        active_next = (ineq_A @ x_next) > ineq_beta
        if np.array_equal(active_next, active):
            return x_next, active_next
        x = x_next
        active = active_next

    # Global convergence fallback via L-BFGS-B on the smooth C^1 strictly convex objective
    def obj_and_grad(z: np.ndarray) -> Tuple[float, np.ndarray]:
        r_eq = delta_tilde_eq @ z - c_tilde_eq
        val_eq = float(r_eq @ (Sigma_tilde_eq_inv @ r_eq))
        grad_eq = 2.0 * (delta_tilde_eq.T @ (Sigma_tilde_eq_inv @ r_eq))
        viol = np.maximum(0.0, ineq_A @ z - ineq_beta)
        val_in = float(np.sum(inv_var * (viol ** 2)))
        grad_in = 2.0 * (ineq_A.T @ (inv_var * viol))
        return val_eq + val_in, grad_eq + grad_in

    res = optimize.minimize(obj_and_grad, x, jac=True, method="L-BFGS-B", options={"gtol": 1e-12, "ftol": 1e-15})
    x_opt = res.x
    return x_opt, (ineq_A @ x_opt) > ineq_beta


def solve_augmented_sheaf(
    sheaf: CellularSheaf,
    x_hat_I: Dict[str, np.ndarray],
    Omega_dict: Dict[str, np.ndarray],
    y_B_dict: Optional[Dict[str, np.ndarray]] = None,
) -> SolveResult:
    """Solve the augmented grounded sheaf (Eq. 3-5, or active-set QP Eq. 6 if E_ineq != empty)."""
    t0 = time.perf_counter()
    sys = sheaf.assemble(x_hat_I=x_hat_I, Omega_dict=Omega_dict, y_B_dict=y_B_dict)

    # Invert block-diagonal Sigma_tilde cleanly
    Sigma_tilde_inv, _ = _cholesky_inv(sys.Sigma_tilde)
    L_eq = sys.delta_tilde_I.T @ Sigma_tilde_inv @ sys.delta_tilde_I
    L_eq = 0.5 * (L_eq + L_eq.T)
    rhs_eq = sys.delta_tilde_I.T @ (Sigma_tilde_inv @ sys.c_tilde)

    has_ineq = sys.ineq_A.shape[0] > 0
    if not has_ineq:
        L_tilde = L_eq
        L_tilde_inv, c_fac = _cholesky_inv(L_tilde)
        x_star = linalg.cho_solve(c_fac, rhs_eq, check_finite=False)
        active_mask = np.zeros(0, dtype=bool)
        eff_delta = sys.delta_tilde_I
        eff_c = sys.c_tilde
        eff_Sigma = sys.Sigma_tilde
    else:
        x_star, active_mask = _solve_cone_qp(
            L_eq=L_eq,
            rhs_eq=rhs_eq,
            ineq_A=sys.ineq_A,
            ineq_beta=sys.ineq_beta,
            ineq_var=sys.ineq_var,
            delta_tilde_eq=sys.delta_tilde_I,
            c_tilde_eq=sys.c_tilde,
            Sigma_tilde_eq_inv=Sigma_tilde_inv,
        )
        if np.any(active_mask):
            A_act = sys.ineq_A[active_mask]
            b_act = sys.ineq_beta[active_mask]
            v_act = sys.ineq_var[active_mask]
            L_tilde = L_eq + (A_act.T * (1.0 / v_act)) @ A_act
            L_tilde = 0.5 * (L_tilde + L_tilde.T)
            L_tilde_inv, _ = _cholesky_inv(L_tilde)
            eff_delta = np.vstack([sys.delta_tilde_I, A_act])
            eff_c = np.concatenate([sys.c_tilde, b_act])
            m0 = sys.Sigma_tilde.shape[0]
            m1 = int(np.sum(active_mask))
            eff_Sigma = np.zeros((m0 + m1, m0 + m1), dtype=float)
            eff_Sigma[:m0, :m0] = sys.Sigma_tilde
            eff_Sigma[m0:, m0:] = np.diag(v_act)
        else:
            L_tilde = L_eq
            L_tilde_inv, _ = _cholesky_inv(L_tilde)
            eff_delta = sys.delta_tilde_I
            eff_c = sys.c_tilde
            eff_Sigma = sys.Sigma_tilde

    # Residuals and T_H1
    eff_Sigma_inv, _ = _cholesky_inv(eff_Sigma)
    eff_h = eff_c - eff_delta @ x_star
    T_H1 = float(eff_h @ (eff_Sigma_inv @ eff_h))
    h_hat = sys.c_tilde - sys.delta_tilde_I @ x_star

    # Raw inter-agent disagreement energy E_edge (Eq. 5 + active inequalities)
    x_hat_vec = sheaf.pack_interior(x_hat_I)
    E_edge = 0.0
    if sys.delta_I.shape[0] > 0:
        r_edge = sys.delta_I @ x_hat_vec - sys.c
        Sigma_inv, _ = _cholesky_inv(sys.Sigma)
        E_edge += float(r_edge @ (Sigma_inv @ r_edge))
    if has_ineq:
        viol_hat = np.maximum(0.0, sys.ineq_A @ x_hat_vec - sys.ineq_beta)
        E_edge += float(np.sum((viol_hat ** 2) / sys.ineq_var))

    # Build unified block slices for GLRT (edges in E_eq, active edges in E_ineq, agents in E_obs)
    eff_block_slices: Dict[Tuple[str, str], slice] = {}
    for eid, sl in sys.eq_edge_slices.items():
        eff_block_slices[("edge", eid)] = sl
    for vid, sl in sys.obs_edge_slices.items():
        eff_block_slices[("agent", vid)] = sl

    if has_ineq and np.any(active_mask):
        # Map each inequality edge whose coordinates are active
        m0 = sys.Sigma_tilde.shape[0]
        active_positions = np.cumsum(active_mask) - 1
        for eid, sl in sys.ineq_edge_slices.items():
            sub_mask = active_mask[sl]
            if np.any(sub_mask):
                idxs = np.where(sub_mask)[0] + sl.start
                start_pos = int(active_positions[idxs[0]]) + m0
                end_pos = int(active_positions[idxs[-1]]) + m0 + 1
                eff_block_slices[("edge", eid)] = slice(start_pos, end_pos)

    q_tilde = int(sys.delta_I.shape[0] + np.sum(active_mask))
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    return SolveResult(
        x_star=x_star,
        x_star_by_agent=sheaf.unpack_interior(x_star),
        h_hat=h_hat,
        T_H1=T_H1,
        E_edge=E_edge,
        q_tilde=q_tilde,
        L_tilde=L_tilde,
        L_tilde_inv=L_tilde_inv,
        active_ineq_mask=active_mask,
        system=sys,
        solve_time_ms=elapsed_ms,
        eff_delta_I=eff_delta,
        eff_c=eff_c,
        eff_Sigma=eff_Sigma,
        eff_h=eff_h,
        eff_block_slices=eff_block_slices,
    )


def compute_schur_glrt(
    sheaf: CellularSheaf,
    result: SolveResult,
    *,
    include_edges: bool = True,
    include_agents: bool = True,
    rcond: float = 1e-10,
) -> List[GLRTScore]:
    """Compute unified leave-one-out Schur-complement GLRT scores (Theorem 1).

    Reuses result.L_tilde_inv from the single Cholesky factorization.
    Handles rank-deficient vector stalks via SVD Moore-Penrose pseudoinverse S_e^dagger
    and assigns Delta E = 0 on pure bridge edges (S_e = 0).
    """
    scores: List[GLRTScore] = []

    for (etype, elem_id), sl in result.eff_block_slices.items():
        if etype == "edge" and not include_edges:
            continue
        if etype == "agent" and not include_agents:
            continue

        A_e = result.eff_delta_I[sl, :]
        Sigma_e = result.eff_Sigma[sl, sl]
        h_e = result.eff_h[sl]
        cost = (
            sheaf.edges[elem_id].verify_cost
            if etype == "edge"
            else sheaf.vertices[elem_id].verify_cost
        )

        # Raw whitened residual ||h_e||^2_{Sigma_e^{-1}}
        Sigma_e_inv, _ = _cholesky_inv(Sigma_e)
        raw_whitened = float(h_e @ (Sigma_e_inv @ h_e))

        # Sheaf Schur complement S_e = Sigma_e - A_e L_tilde^{-1} A_e^T (Eq. 11)
        S_e = Sigma_e - A_e @ result.L_tilde_inv @ A_e.T
        S_e = 0.5 * (S_e + S_e.T)

        # Eigen-decomposition for stable symmetric PSD pseudoinverse S_e^dagger
        eigvals, eigvecs = linalg.eigh(S_e)
        scale = max(float(np.max(np.abs(np.diag(Sigma_e)))), 1.0)
        tol = rcond * scale
        pos = eigvals > tol
        rank = int(np.sum(pos))

        if rank == 0:
            delta_E = 0.0
            p_val = 1.0
            surprisal = 0.0
        else:
            proj = eigvecs[:, pos].T @ h_e
            delta_E = float(np.sum((proj ** 2) / eigvals[pos]))
            p_val = float(stats.chi2.sf(max(delta_E, 0.0), df=rank))
            log_sf = float(stats.chi2.logsf(max(delta_E, 0.0), df=rank))
            surprisal = -log_sf if np.isfinite(log_sf) else max(delta_E, 0.0)

        scores.append(
            GLRTScore(
                element_id=elem_id,
                element_type=etype,  # type: ignore[arg-type]
                delta_E=delta_E,
                cost=cost,
                score_per_cost=delta_E / cost,
                raw_whitened_residual=raw_whitened,
                rank=rank,
                p_value=p_val,
                surprisal_per_cost=surprisal / cost,
            )
        )

    # Add inactive inequality edges with score 0 if edges are included
    if include_edges:
        scored_edges = {s.element_id for s in scores if s.element_type == "edge"}
        for eid in sheaf.ineq_edge_ids:
            if eid not in scored_edges:
                cost = sheaf.edges[eid].verify_cost
                scores.append(
                    GLRTScore(
                        element_id=eid,
                        element_type="edge",
                        delta_E=0.0,
                        cost=cost,
                        score_per_cost=0.0,
                        raw_whitened_residual=0.0,
                        rank=0,
                        p_value=1.0,
                        surprisal_per_cost=0.0,
                    )
                )

    scores.sort(key=lambda s: s.score_per_cost, reverse=True)
    return scores


def grounded_spectral_gap(
    sheaf: CellularSheaf,
    precondition: Literal["none", "jacobi"] = "jacobi",
) -> Tuple[float, float, float]:
    """Compute (lambda_1, lambda_max, cond) of the grounded inter-agent Laplacian L_bar_II.

    Implements Proposition 2 spectral metrics on L_II = delta_I^T Sigma^{-1} delta_I.
    """
    dummy_x = {vid: np.zeros(sheaf.vertices[vid].dim) for vid in sheaf.interior_ids}
    dummy_O = {vid: np.eye(sheaf.vertices[vid].dim) for vid in sheaf.interior_ids}
    dummy_y = {wid: np.zeros(sheaf.vertices[wid].dim) for wid in sheaf.boundary_ids}
    sys = sheaf.assemble(dummy_x, dummy_O, dummy_y if sheaf.boundary_ids else None)

    if sys.delta_I.shape[0] == 0:
        return 0.0, 0.0, float("inf")

    Sigma_inv, _ = _cholesky_inv(sys.Sigma)
    L_II = sys.delta_I.T @ Sigma_inv @ sys.delta_I
    L_II = 0.5 * (L_II + L_II.T)

    if precondition == "none":
        L_bar = L_II
    else:
        # Block-diagonal Jacobi preconditioner D_II (or diagonal fallback if a block is singular)
        D_inv_sqrt = np.zeros_like(L_II)
        for vid in sheaf.interior_ids:
            sl = sheaf.interior_slices[vid]
            blk = 0.5 * (L_II[sl, sl] + L_II[sl, sl].T)
            vals, vecs = linalg.eigh(blk)
            inv_s = np.where(vals > 1e-12, 1.0 / np.sqrt(np.maximum(vals, 1e-12)), 1.0)
            D_inv_sqrt[sl, sl] = (vecs * inv_s) @ vecs.T
        L_bar = D_inv_sqrt @ L_II @ D_inv_sqrt
        L_bar = 0.5 * (L_bar + L_bar.T)

    eigs = linalg.eigvalsh(L_bar)
    lam_1 = 0.0 if float(eigs[0]) < 1e-12 else float(eigs[0])
    lam_max = 0.0 if float(eigs[-1]) < 1e-12 else float(eigs[-1])
    cond = (lam_max / lam_1) if lam_1 > 0.0 else float("inf")
    return lam_1, lam_max, cond
