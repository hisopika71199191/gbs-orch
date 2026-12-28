"""Closed-Loop Selective Orchestrator: GroundedSheafOrch (Algorithm 1).

Implements Section 4.2 of the paper with clean ablation switches matching Table 2:
- Case A: Certified consistent -> terminate & synthesize
- Case B: Resolvable local drift -> re-prompt only top-k agents on interface diffs & pinned citations
- Case C: Statistically significant obstruction -> refuse consensus, localize via Schur GLRT,
          invoke external verification tool on top candidate, pin verified truth into B
- Budget-capped auditable abstention after T_max rounds
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Literal, Optional, Tuple

import numpy as np

from belief_sheaves.calibration import TwoTierCalibrator
from belief_sheaves.llm_client import AgentInterface, AgentPayload, TokenLedger
from belief_sheaves.sheaf import CellularSheaf
from belief_sheaves.solver import GLRTScore, SolveResult, compute_schur_glrt, solve_augmented_sheaf


@dataclass
class VerificationOutcome:
    """Result returned by an external deterministic verification tool in Case C."""

    element_type: Literal["edge", "agent"]
    element_id: str
    was_corrupted: bool
    # For an agent fault: verified ground-truth belief vector to pin into B
    verified_agent_value: Optional[np.ndarray] = None
    # For an edge fault: updated offset/maps or flag to excise the corrupted edge
    excise_edge: bool = False
    verified_edge_offset: Optional[np.ndarray] = None
    verified_edge_covariance: Optional[np.ndarray] = None
    notes: str = ""


ToolVerifierFn = Callable[[str, str, CellularSheaf, SolveResult], VerificationOutcome]


@dataclass
class OrchestratorConfig:
    """Configuration & ablation flags for GroundedSheafOrch."""

    max_rounds: int = 3
    top_k_sync: int = 2
    epsilon_edge: float = 0.5
    alpha: float = 0.05
    threshold_mode: str = "conformal_or_chi2"
    enable_tier2_resample: bool = True
    # Ablation switches (Table 2)
    use_calibration: bool = True
    fixed_threshold: float = 2.0
    localization_mode: Literal["schur_glrt", "raw_residual", "surprisal", "random"] = "schur_glrt"
    include_agent_faults: bool = True
    use_boundary_pinning: bool = True
    random_seed: int = 42


@dataclass
class RoundLog:
    round_idx: int
    case: Literal["A_consistent", "B_local_drift", "C_obstruction"]
    T_H1: float
    E_edge: float
    tau_alpha: float
    action_summary: str
    top_candidate: Optional[Tuple[str, str, float]] = None


@dataclass
class OrchestrationReport:
    """Final output and diagnostics of GroundedSheafOrch."""

    status: Literal["consistent", "resolved", "abstained"]
    x_star_by_agent: Dict[str, np.ndarray]
    y_B_final: Dict[str, np.ndarray]
    flagged_obstruction: bool
    first_localized: Optional[Tuple[str, str]]  # (element_type, element_id)
    ranked_candidates: List[GLRTScore]
    tool_calls_used: int
    rounds_used: int
    initial_T_H1: float
    final_T_H1: float
    final_E_edge: float
    tokens: TokenLedger
    trace: List[RoundLog] = field(default_factory=list)


class GroundedSheafOrch:
    """Closed-loop Grounded Belief Sheaf orchestrator implementing Algorithm 1."""

    def __init__(
        self,
        calibrator: Optional[TwoTierCalibrator] = None,
        config: Optional[OrchestratorConfig] = None,
    ) -> None:
        self.calibrator = calibrator or TwoTierCalibrator()
        self.config = config or OrchestratorConfig()
        self._rng = np.random.default_rng(self.config.random_seed)

    def _strip_boundaries(
        self,
        sheaf: CellularSheaf,
    ) -> CellularSheaf:
        """Ablation helper: drop boundary vertices B (and incident I-B edges) when unpinned."""
        interior_vs = [v for v in sheaf.vertices.values() if not v.is_boundary]
        interior_set = {v.id for v in interior_vs}
        interior_es = [
            e for e in sheaf.edges.values() if e.source in interior_set and e.target in interior_set
        ]
        return CellularSheaf(interior_vs, interior_es)

    def _select_candidate(self, scores: List[GLRTScore]) -> Optional[GLRTScore]:
        eligible = [s for s in scores if s.rank > 0]
        if not eligible:
            return None
        mode = self.config.localization_mode
        if mode == "schur_glrt":
            return max(eligible, key=lambda s: s.score_per_cost)
        if mode == "surprisal":
            return max(eligible, key=lambda s: s.surprisal_per_cost)
        if mode == "raw_residual":
            return max(eligible, key=lambda s: s.raw_whitened_residual / s.cost)
        if mode == "random":
            idx = int(self._rng.integers(0, len(eligible)))
            return eligible[idx]
        raise ValueError(f"Unknown localization_mode: {mode}")

    def run(
        self,
        sheaf: CellularSheaf,
        agents: Dict[str, AgentInterface],
        y_B_init: Optional[Dict[str, np.ndarray]] = None,
        verifier: Optional[ToolVerifierFn] = None,
        initial_payloads: Optional[Dict[str, AgentPayload]] = None,
        initial_tokens: Optional[TokenLedger] = None,
    ) -> OrchestrationReport:
        """Execute Algorithm 1 on an instance.

        Passing `initial_payloads` allows sharing exact Round-0 extractions across
        GroundedSheafOrch, ablations, and Baseline 4 (Structured MAX-SAT) for fair pairing.
        """
        cfg = self.config
        tokens = initial_tokens.copy() if initial_tokens is not None else TokenLedger()

        curr_sheaf = sheaf if cfg.use_boundary_pinning else self._strip_boundaries(sheaf)
        curr_y_B: Dict[str, np.ndarray] = (
            dict(y_B_init or {}) if cfg.use_boundary_pinning else {}
        )

        # Round 0 parallel rollout (m=1 default)
        x_hat_I: Dict[str, np.ndarray] = {}
        Omega_dict: Dict[str, np.ndarray] = {}
        payloads: Dict[str, AgentPayload] = {}

        for vid in curr_sheaf.interior_ids:
            vspec = curr_sheaf.vertices[vid]
            if initial_payloads is not None and vid in initial_payloads:
                pl = initial_payloads[vid]
                if initial_tokens is None:
                    tokens.add("round0", pl.prompt_tokens, pl.completion_tokens)
            else:
                pl, p_tok, c_tok = agents[vid].extract(n_samples=1)
                tokens.add("round0", p_tok, c_tok)
            payloads[vid] = pl
            x_hat_I[vid] = pl.belief_vector.copy()
            if cfg.use_calibration:
                Omega_dict[vid] = self.calibrator.get_agent_covariance(
                    model_family=pl.model_family,
                    dim=vspec.dim,
                    confidence_band=pl.confidence_band,
                    field_names=vspec.field_names,
                    n_samples=1,
                )
            else:
                Omega_dict[vid] = np.eye(vspec.dim, dtype=float)

        trace: List[RoundLog] = []
        flagged_obstruction = False
        first_localized: Optional[Tuple[str, str]] = None
        last_scores: List[GLRTScore] = []
        tool_calls = 0
        initial_T_H1 = 0.0
        verified_elements: set[Tuple[str, str]] = set()
        sol: Optional[SolveResult] = None

        for t in range(cfg.max_rounds):
            if not curr_sheaf.interior_ids:
                # All vertices pinned into B
                return OrchestrationReport(
                    status="resolved" if tool_calls > 0 else "consistent",
                    x_star_by_agent={},
                    y_B_final=curr_y_B,
                    flagged_obstruction=flagged_obstruction,
                    first_localized=first_localized,
                    ranked_candidates=last_scores,
                    tool_calls_used=tool_calls,
                    rounds_used=t + 1,
                    initial_T_H1=initial_T_H1,
                    final_T_H1=0.0,
                    final_E_edge=0.0,
                    tokens=tokens,
                    trace=trace,
                )

            sol = solve_augmented_sheaf(
                curr_sheaf,
                x_hat_I=x_hat_I,
                Omega_dict=Omega_dict,
                y_B_dict=curr_y_B if curr_sheaf.boundary_ids else None,
            )
            tau = (
                self.calibrator.get_threshold(sol.q_tilde, mode=cfg.threshold_mode)
                if cfg.use_calibration
                else cfg.fixed_threshold
            )

            # Tier-2 targeted m=3 resampling on borderline Round-0 instances
            if (
                t == 0
                and cfg.use_calibration
                and cfg.enable_tier2_resample
                and self.calibrator.in_borderline_band(sol.T_H1, tau)
            ):
                agent_pulls = [
                    (
                        vid,
                        float(
                            (x_hat_I[vid] - sol.x_star_by_agent[vid])
                            @ np.linalg.solve(Omega_dict[vid], x_hat_I[vid] - sol.x_star_by_agent[vid])
                        ),
                    )
                    for vid in curr_sheaf.interior_ids
                ]
                agent_pulls.sort(key=lambda p: p[1], reverse=True)
                for vid, _ in agent_pulls[:2]:
                    vspec = curr_sheaf.vertices[vid]
                    pl_m, p_tok, c_tok = agents[vid].extract(n_samples=3)
                    tokens.add("tier2_resample", p_tok, c_tok)
                    x_hat_I[vid] = pl_m.belief_vector.copy()
                    Omega_dict[vid] = self.calibrator.get_agent_covariance(
                        model_family=pl_m.model_family,
                        dim=vspec.dim,
                        confidence_band=pl_m.confidence_band,
                        field_names=vspec.field_names,
                        n_samples=3,
                    )
                sol = solve_augmented_sheaf(
                    curr_sheaf,
                    x_hat_I=x_hat_I,
                    Omega_dict=Omega_dict,
                    y_B_dict=curr_y_B if curr_sheaf.boundary_ids else None,
                )
                tau = self.calibrator.get_threshold(sol.q_tilde, mode=cfg.threshold_mode)

            if t == 0:
                initial_T_H1 = sol.T_H1

            # --- Case A: Certified Consistent ---
            if sol.E_edge <= cfg.epsilon_edge and sol.T_H1 <= tau:
                tokens.add("synthesis", prompt_tokens=160, completion_tokens=90)
                trace.append(
                    RoundLog(
                        round_idx=t,
                        case="A_consistent",
                        T_H1=sol.T_H1,
                        E_edge=sol.E_edge,
                        tau_alpha=tau,
                        action_summary="Certified consistent; synthesized grounded output.",
                    )
                )
                return OrchestrationReport(
                    status="resolved" if tool_calls > 0 else "consistent",
                    x_star_by_agent=sol.x_star_by_agent,
                    y_B_final=curr_y_B,
                    flagged_obstruction=flagged_obstruction,
                    first_localized=first_localized,
                    ranked_candidates=last_scores,
                    tool_calls_used=tool_calls,
                    rounds_used=t + 1,
                    initial_T_H1=initial_T_H1,
                    final_T_H1=sol.T_H1,
                    final_E_edge=sol.E_edge,
                    tokens=tokens,
                    trace=trace,
                )

            # --- Case B: Resolvable Local Drift ---
            if sol.T_H1 <= tau:
                pulls = []
                for vid in curr_sheaf.interior_ids:
                    diff = x_hat_I[vid] - sol.x_star_by_agent[vid]
                    maha = float(np.sqrt(max(0.0, diff @ np.linalg.solve(Omega_dict[vid], diff))))
                    pulls.append((vid, maha))
                pulls.sort(key=lambda p: p[1], reverse=True)
                selected = [vid for vid, _ in pulls[: cfg.top_k_sync]]

                pinned_str = ", ".join(
                    f"{wid}={np.round(val, 3).tolist()}" for wid, val in curr_y_B.items()
                )
                for vid in selected:
                    target_v = sol.x_star_by_agent[vid]
                    diff_str = (
                        f"Current={np.round(x_hat_I[vid], 3).tolist()}, "
                        f"InterfaceTarget={np.round(target_v, 3).tolist()}"
                    )
                    pl_new, p_tok, c_tok = agents[vid].reprompt_diff(
                        target_x_v=target_v,
                        interface_diff=diff_str,
                        pinned_citations=pinned_str,
                    )
                    tokens.add("sync_debate", p_tok, c_tok)
                    x_hat_I[vid] = pl_new.belief_vector.copy()

                trace.append(
                    RoundLog(
                        round_idx=t,
                        case="B_local_drift",
                        T_H1=sol.T_H1,
                        E_edge=sol.E_edge,
                        tau_alpha=tau,
                        action_summary=f"Selective top-{len(selected)} re-prompt: {selected}",
                    )
                )
                continue

            # --- Case C: Statistically Significant Obstruction (Refuse Consensus) ---
            flagged_obstruction = True
            scores = compute_schur_glrt(
                curr_sheaf,
                sol,
                include_edges=True,
                include_agents=cfg.include_agent_faults,
            )
            last_scores = scores
            unverified = [
                s for s in scores if (s.element_type, s.element_id) not in verified_elements
            ]
            chosen = self._select_candidate(unverified)

            if chosen is None:
                trace.append(
                    RoundLog(
                        round_idx=t,
                        case="C_obstruction",
                        T_H1=sol.T_H1,
                        E_edge=sol.E_edge,
                        tau_alpha=tau,
                        action_summary="No remaining identifiable candidate; halting.",
                    )
                )
                break

            if first_localized is None:
                first_localized = (chosen.element_type, chosen.element_id)

            verified_elements.add((chosen.element_type, chosen.element_id))
            tool_calls += 1

            if verifier is None:
                # Detection/localization-only mode without interactive verifier
                trace.append(
                    RoundLog(
                        round_idx=t,
                        case="C_obstruction",
                        T_H1=sol.T_H1,
                        E_edge=sol.E_edge,
                        tau_alpha=tau,
                        action_summary=f"Flagged ({chosen.element_type}:{chosen.element_id}); no verifier supplied.",
                        top_candidate=(chosen.element_type, chosen.element_id, chosen.score_per_cost),
                    )
                )
                break

            outcome = verifier(chosen.element_type, chosen.element_id, curr_sheaf, sol)
            action_msg = (
                f"Verified {chosen.element_type}:{chosen.element_id} "
                f"(corrupted={outcome.was_corrupted})"
            )

            if chosen.element_type == "agent":
                if outcome.verified_agent_value is not None:
                    curr_sheaf, curr_y_B = curr_sheaf.with_pinned_vertex(
                        chosen.element_id,
                        outcome.verified_agent_value,
                        existing_y_B=curr_y_B,
                    )
                    x_hat_I.pop(chosen.element_id, None)
                    Omega_dict.pop(chosen.element_id, None)
            else:
                if outcome.excise_edge:
                    curr_sheaf = curr_sheaf.without_edge(chosen.element_id)
                elif outcome.verified_edge_offset is not None or outcome.verified_edge_covariance is not None:
                    curr_sheaf = curr_sheaf.with_updated_edge(
                        chosen.element_id,
                        offset=outcome.verified_edge_offset,
                        covariance=outcome.verified_edge_covariance,
                    )

            trace.append(
                RoundLog(
                    round_idx=t,
                    case="C_obstruction",
                    T_H1=sol.T_H1,
                    E_edge=sol.E_edge,
                    tau_alpha=tau,
                    action_summary=action_msg,
                    top_candidate=(chosen.element_type, chosen.element_id, chosen.score_per_cost),
                )
            )

        # Budget exhausted -> honest abstention & contradiction-localization report
        assert sol is not None
        return OrchestrationReport(
            status="abstained",
            x_star_by_agent=sol.x_star_by_agent,
            y_B_final=curr_y_B,
            flagged_obstruction=flagged_obstruction,
            first_localized=first_localized,
            ranked_candidates=last_scores,
            tool_calls_used=tool_calls,
            rounds_used=len(trace),
            initial_T_H1=initial_T_H1,
            final_T_H1=sol.T_H1,
            final_E_edge=sol.E_edge,
            tokens=tokens,
            trace=trace,
        )
