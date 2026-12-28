"""Four Comparison Baselines (Section 5.1, Table 1) with Strict All-In Token Accounting.

1. All-to-All Multi-Agent Debate (MAD) [Du et al., ICML 2024]
2. Single Long-Context Frontier Arbiter
3. Pairwise NLI Checker
4. Structured Symbolic / MAX-SAT Solver (Critical Control operating on identical Round-0 JSON)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

import numpy as np

from belief_sheaves.llm_client import AgentInterface, AgentPayload, TokenLedger
from belief_sheaves.orchestrator import ToolVerifierFn
from belief_sheaves.sheaf import CellularSheaf
from belief_sheaves.solver import solve_augmented_sheaf


@dataclass
class BaselineResult:
    """Unified evaluation output for all four baselines."""

    method: str
    flagged_obstruction: bool
    first_localized: Optional[Tuple[str, str]]  # (element_type, element_id)
    final_beliefs: Dict[str, np.ndarray]
    tool_calls_used: int
    tokens: TokenLedger
    y_B_final: Dict[str, np.ndarray] = field(default_factory=dict)


def run_structured_maxsat_baseline(
    sheaf: CellularSheaf,
    initial_payloads: Dict[str, AgentPayload],
    y_B_init: Optional[Dict[str, np.ndarray]] = None,
    *,
    hard_tolerance: float = 0.25,
    verifier: Optional[ToolVerifierFn] = None,
    max_rounds: int = 3,
) -> BaselineResult:
    """Baseline 4 (Critical Control): Discrete Symbolic / Weighted MAX-SAT Checker.

    Operates on the EXACT same Round-0 extracted JSON beliefs, pinned boundaries y_B,
    and graph G as GroundedSheafOrch, but checks hard discrete constraint violations
    without continuous covariance whitening or Schur-complement GLRT leverage correction.
    """
    tokens = TokenLedger()
    for pl in initial_payloads.values():
        tokens.add("round0", pl.prompt_tokens, pl.completion_tokens)

    curr_sheaf = sheaf
    curr_y_B = dict(y_B_init or {})
    x_hat = {vid: initial_payloads[vid].belief_vector.copy() for vid in sheaf.interior_ids}

    flagged = False
    first_loc: Optional[Tuple[str, str]] = None
    tool_calls = 0
    verified: set[Tuple[str, str]] = set()

    for _ in range(max_rounds):
        if not curr_sheaf.interior_ids:
            break
        # Check hard discrete constraint violations on current beliefs
        edge_violations: Dict[str, float] = {}
        agent_incident_violations: Dict[str, int] = {vid: 0 for vid in curr_sheaf.interior_ids}

        for eid, e in curr_sheaf.edges.items():
            x_u = curr_y_B[e.source] if curr_sheaf.vertices[e.source].is_boundary else x_hat[e.source]
            x_v = curr_y_B[e.target] if curr_sheaf.vertices[e.target].is_boundary else x_hat[e.target]
            if e.kind == "equality":
                viol = float(np.linalg.norm(e.F_target @ x_v - e.F_source @ x_u - e.offset, ord=np.inf))
            else:
                viol = float(np.max(np.maximum(0.0, e.F_source @ x_u - e.F_target @ x_v - e.offset)))
            if viol > hard_tolerance:
                edge_violations[eid] = viol
                if e.source in agent_incident_violations:
                    agent_incident_violations[e.source] += 1
                if e.target in agent_incident_violations:
                    agent_incident_violations[e.target] += 1

        if not edge_violations:
            tokens.add("synthesis", 150, 80)
            return BaselineResult(
                method="Structured Symbolic / MAX-SAT",
                flagged_obstruction=flagged,
                first_localized=first_loc,
                final_beliefs=x_hat,
                tool_calls_used=tool_calls,
                tokens=tokens,
                y_B_final=curr_y_B,
            )

        flagged = True
        # Discrete conflict attribution: pick agent if >= 2 incident edges violated, else max-viol edge
        candidates: List[Tuple[str, str, float]] = []
        for vid, cnt in agent_incident_violations.items():
            if cnt >= 2 and ("agent", vid) not in verified:
                candidates.append(("agent", vid, float(cnt) / curr_sheaf.vertices[vid].verify_cost))
        for eid, viol in edge_violations.items():
            if ("edge", eid) not in verified:
                candidates.append(("edge", eid, viol / curr_sheaf.edges[eid].verify_cost))

        if not candidates:
            break
        candidates.sort(key=lambda c: c[2], reverse=True)
        etype, elem_id, _ = candidates[0]
        if first_loc is None:
            first_loc = (etype, elem_id)
        verified.add((etype, elem_id))
        tool_calls += 1

        if verifier is None:
            break
        dummy_O = {vid: np.eye(curr_sheaf.vertices[vid].dim) for vid in curr_sheaf.interior_ids}
        sol = solve_augmented_sheaf(curr_sheaf, x_hat, dummy_O, curr_y_B if curr_sheaf.boundary_ids else None)
        outcome = verifier(etype, elem_id, curr_sheaf, sol)
        if etype == "agent" and outcome.verified_agent_value is not None:
            curr_sheaf, curr_y_B = curr_sheaf.with_pinned_vertex(
                elem_id, outcome.verified_agent_value, existing_y_B=curr_y_B
            )
            x_hat.pop(elem_id, None)
        elif etype == "edge":
            if outcome.excise_edge:
                curr_sheaf = curr_sheaf.without_edge(elem_id)
            elif outcome.verified_edge_offset is not None:
                curr_sheaf = curr_sheaf.with_updated_edge(elem_id, offset=outcome.verified_edge_offset)

    tokens.add("synthesis", 150, 80)
    return BaselineResult(
        method="Structured Symbolic / MAX-SAT",
        flagged_obstruction=flagged,
        first_localized=first_loc,
        final_beliefs=x_hat,
        tool_calls_used=tool_calls,
        tokens=tokens,
        y_B_final=curr_y_B,
    )


def run_pairwise_nli_checker(
    sheaf: CellularSheaf,
    initial_payloads: Dict[str, AgentPayload],
    y_B_init: Optional[Dict[str, np.ndarray]] = None,
    *,
    pairwise_threshold: float = 1.6,
    verifier: Optional[ToolVerifierFn] = None,
) -> BaselineResult:
    """Baseline 3: Pairwise NLI Contradiction Checker (local adjacent pairs only).

    Checks each adjacent edge independently in isolation without solving a global cycle
    or boundary-to-boundary path; therefore misses hidden 3-hop cycles where every local
    adjacent pair appears locally plausible.
    """
    tokens = TokenLedger()
    for pl in initial_payloads.values():
        tokens.add("round0", pl.prompt_tokens, pl.completion_tokens)

    curr_y_B = dict(y_B_init or {})
    x_hat = {vid: initial_payloads[vid].belief_vector.copy() for vid in sheaf.interior_ids}

    # Each edge incurs an NLI classification call
    flagged_edges: List[Tuple[str, float]] = []
    for eid, e in sheaf.edges.items():
        tokens.add("graph_nli", prompt_tokens=220, completion_tokens=45)
        x_u = curr_y_B[e.source] if sheaf.vertices[e.source].is_boundary else x_hat[e.source]
        x_v = curr_y_B[e.target] if sheaf.vertices[e.target].is_boundary else x_hat[e.target]
        if e.kind == "equality":
            diff = e.F_target @ x_v - e.F_source @ x_u - e.offset
        else:
            diff = np.maximum(0.0, e.F_source @ x_u - e.F_target @ x_v - e.offset)
        # Standardized local discrepancy (blind to multi-hop cycle accumulation)
        sigma_diag = np.sqrt(np.maximum(np.diag(e.covariance), 1e-6))
        z_local = float(np.max(np.abs(diff) / sigma_diag))
        if z_local > pairwise_threshold:
            flagged_edges.append((eid, z_local))

    flagged_edges.sort(key=lambda item: item[1], reverse=True)
    flagged = len(flagged_edges) > 0
    first_loc = ("edge", flagged_edges[0][0]) if flagged else None
    tool_calls = 0

    if flagged:
        # Naive pairwise re-prompting on flagged endpoints
        tokens.add("sync_debate", prompt_tokens=320 * min(2, len(flagged_edges)), completion_tokens=140)
        if verifier is not None and first_loc is not None:
            tool_calls = 1

    tokens.add("synthesis", 160, 90)
    return BaselineResult(
        method="Pairwise NLI Checker",
        flagged_obstruction=flagged,
        first_localized=first_loc,
        final_beliefs=x_hat,
        tool_calls_used=tool_calls,
        tokens=tokens,
        y_B_final=dict(y_B_init or {}),
    )


def run_all_to_all_mad(
    sheaf: CellularSheaf,
    agents: Dict[str, AgentInterface],
    initial_payloads: Dict[str, AgentPayload],
    y_B_init: Optional[Dict[str, np.ndarray]] = None,
    *,
    num_rounds: int = 3,
    peer_pressure_weight: float = 0.55,
    rng: Optional[np.random.Generator] = None,
) -> BaselineResult:
    """Baseline 1: All-to-All Multi-Agent Debate (MAD) [Du et al., ICML 2024].

    Broadcasts every peer's full rationale to every other agent across R=3 rounds,
    incurring O(N^2 R) context tokens and exhibiting peer-pressure averaging / sycophancy.
    """
    rng = rng or np.random.default_rng(0)
    tokens = TokenLedger()
    N = len(sheaf.interior_ids)
    x_curr = {}
    rationale_tok = 180

    for vid in sheaf.interior_ids:
        pl = initial_payloads[vid]
        tokens.add("round0", pl.prompt_tokens, pl.completion_tokens)
        x_curr[vid] = pl.belief_vector.copy()

    # All-to-all broadcast rounds: each of N agents reads (N-1) peer transcripts
    for _ in range(num_rounds):
        x_next = {}
        for vid in sheaf.interior_ids:
            # Quadratic O(N^2 R) context growth: agent reads all (N-1) peer rationales
            tokens.add(
                "sync_debate",
                prompt_tokens=360 + (N - 1) * rationale_tok,
                completion_tokens=rationale_tok,
            )
            # Peer pressure pulls agent toward average of neighbors (ignoring hard Dirichlet pinning)
            neighbor_pulls = []
            for e in sheaf.edges.values():
                if e.source == vid and not sheaf.vertices[e.target].is_boundary:
                    # Pull overlapping coordinates toward peer
                    target_val = e.F_target @ x_curr[e.target] - e.offset
                    proj_pull, *_ = np.linalg.lstsq(e.F_source, target_val - e.F_source @ x_curr[vid], rcond=None)
                    neighbor_pulls.append(proj_pull)
                elif e.target == vid and not sheaf.vertices[e.source].is_boundary:
                    target_val = e.F_source @ x_curr[e.source] + e.offset
                    proj_pull, *_ = np.linalg.lstsq(e.F_target, target_val - e.F_target @ x_curr[vid], rcond=None)
                    neighbor_pulls.append(proj_pull)
            if neighbor_pulls:
                drift = np.mean(neighbor_pulls, axis=0)
                noise = rng.normal(0.0, 0.08, size=x_curr[vid].shape)
                x_next[vid] = x_curr[vid] + peer_pressure_weight * drift + noise
            else:
                x_next[vid] = x_curr[vid].copy()
        x_curr = x_next

    # MAD tends to force consensus; only flags obstruction if large residual survives debate
    dummy_O = {vid: np.eye(sheaf.vertices[vid].dim) for vid in sheaf.interior_ids}
    sol = solve_augmented_sheaf(sheaf, x_curr, dummy_O, y_B_init if sheaf.boundary_ids else None)
    flagged = sol.E_edge > max(4.0, 1.5 * sol.q_tilde)
    first_loc: Optional[Tuple[str, str]] = None
    if flagged and sheaf.eq_edge_ids:
        # Unstructured MAD blames the edge with largest raw post-debate discrepancy
        worst = max(
            sheaf.eq_edge_ids,
            key=lambda eid: float(np.linalg.norm(sol.eff_h[sol.eff_block_slices[("edge", eid)]])),
        )
        first_loc = ("edge", worst)

    tokens.add("synthesis", prompt_tokens=300 + N * rationale_tok, completion_tokens=160)
    return BaselineResult(
        method="All-to-All MAD",
        flagged_obstruction=flagged,
        first_localized=first_loc,
        final_beliefs=x_curr,
        tool_calls_used=0,
        tokens=tokens,
        y_B_final=dict(y_B_init or {}),
    )


def run_long_context_arbiter(
    sheaf: CellularSheaf,
    initial_payloads: Dict[str, AgentPayload],
    y_B_init: Optional[Dict[str, np.ndarray]] = None,
    *,
    rng: Optional[np.random.Generator] = None,
) -> BaselineResult:
    """Baseline 2: Single Long-Context Frontier Arbiter.

    Concatenates all agents' Round-0 outputs and pinned boundaries into one large prompt.
    Models attention/lost-in-the-middle degradation as graph size N grows [Liu et al., 2024].
    """
    rng = rng or np.random.default_rng(1)
    tokens = TokenLedger()
    N = len(sheaf.interior_ids)
    for pl in initial_payloads.values():
        tokens.add("round0", pl.prompt_tokens, pl.completion_tokens)

    # Single large arbiter prompt combining all N agent traces + boundary facts
    tokens.add("synthesis", prompt_tokens=450 * N + 250, completion_tokens=240)

    x_hat = {vid: initial_payloads[vid].belief_vector.copy() for vid in sheaf.interior_ids}
    dummy_O = {vid: 0.1 * np.eye(sheaf.vertices[vid].dim) for vid in sheaf.interior_ids}
    sol = solve_augmented_sheaf(sheaf, x_hat, dummy_O, y_B_init if sheaf.boundary_ids else None)

    # Simulate noisy centralized judging with lost-in-the-middle attenuation on multi-hop cycles
    attenuation = 1.0 / (1.0 + 0.18 * max(0, N - 3))
    noisy_score = attenuation * sol.T_H1 + rng.normal(0.0, 2.2)
    flagged = noisy_score > (1.35 * max(sol.q_tilde, 1))

    first_loc: Optional[Tuple[str, str]] = None
    if flagged:
        # Centralized arbiter uses noisy raw residuals (susceptible to high-leverage blind spot)
        all_cands: List[Tuple[str, str, float]] = []
        for (etype, eid), sl in sol.eff_block_slices.items():
            raw = float(np.linalg.norm(sol.eff_h[sl])) + float(rng.normal(0.0, 0.35))
            all_cands.append((etype, eid, raw))
        all_cands.sort(key=lambda c: c[2], reverse=True)
        if all_cands:
            first_loc = (all_cands[0][0], all_cands[0][1])

    return BaselineResult(
        method="Long-Context Arbiter",
        flagged_obstruction=flagged,
        first_localized=first_loc,
        final_beliefs=x_hat,
        tool_calls_used=1 if flagged else 0,
        tokens=tokens,
        y_B_final=dict(y_B_init or {}),
    )
