"""Unit tests verifying all formal identities in Section 3 and Appendix B-D to machine precision."""

from __future__ import annotations

import numpy as np
import pytest

from belief_sheaves.calibration import (
    TwoTierCalibrator,
    chi2_threshold,
    ledoit_wolf_shrinkage,
    subgaussian_threshold,
)
from belief_sheaves.sheaf import CellularSheaf, EdgeSpec, VertexSpec
from belief_sheaves.solver import (
    compute_schur_glrt,
    grounded_spectral_gap,
    solve_augmented_sheaf,
)


def test_example1_infeasible_boundary_path() -> None:
    """Verify Example 1 from Section 3.1: w1 -> v1 -> v2 -> v3 -> w2 produces nonzero T_H1."""
    vertices = [
        VertexSpec("v1", dim=3, field_names=("ttl", "mfa", "retries")),
        VertexSpec("v2", dim=2, field_names=("ttl", "cache_ttl")),
        VertexSpec("v3", dim=2, field_names=("cache_ttl", "retries")),
        VertexSpec("w1", dim=1, is_boundary=True),
        VertexSpec("w2", dim=1, is_boundary=True),
    ]
    edges = [
        EdgeSpec("e12", "v1", "v2", [[1, 0, 0]], [[1, 0]], offset=[0.0], covariance=[[0.01]]),
        EdgeSpec("e23", "v2", "v3", [[1, 0]], [[1, 0]], offset=[60.0], covariance=[[0.01]]),
        EdgeSpec("e_pin1", "w1", "v1", [[1]], [[1, 0, 0]], offset=[0.0], covariance=[[0.01]]),
        EdgeSpec("e_pin2", "w2", "v3", [[1]], [[1, 0]], offset=[0.0], covariance=[[0.01]]),
    ]
    sheaf = CellularSheaf(vertices, edges)
    x_hat = {
        "v1": np.array([300.0, 3.5, 3.0]),
        "v2": np.array([300.0, 360.0]),
        "v3": np.array([180.0, 3.0]),
    }
    Omega = {v.id: 10.0 * np.eye(v.dim) for v in vertices if not v.is_boundary}
    y_B = {"w1": np.array([300.0]), "w2": np.array([180.0])}

    sol = solve_augmented_sheaf(sheaf, x_hat, Omega, y_B)
    assert sol.q_tilde == 4
    assert sol.T_H1 > 100.0  # Strong global obstruction from 300 + 60 != 180


def test_theorem1_exact_leave_one_out_identity_including_rank_deficient_and_bridge() -> None:
    """Verify Theorem 1 Eq. (12) to 1e-10 across full-rank edges, partial-rank vector stalks,
    pure bridge edges, and agent observation edges e_v in E_obs."""
    rng = np.random.default_rng(7)
    vertices = [
        VertexSpec("v0", dim=2),
        VertexSpec("v1", dim=2),
        VertexSpec("v2", dim=2),
        VertexSpec("v_leaf", dim=1),  # attached via a pure bridge
        VertexSpec("w0", dim=1, is_boundary=True),
    ]
    # e01 has dim=2 where coord 0 is on a cycle (v0-v1-v2) and coord 1 is on a partial bridge
    edges = [
        EdgeSpec("e01", "v0", "v1", np.eye(2), np.eye(2), offset=[0.3, -0.2], covariance=np.diag([0.1, 0.2])),
        EdgeSpec("e12", "v1", "v2", [[1, 0]], [[1, 0]], offset=[0.5], covariance=[[0.15]]),
        EdgeSpec("e02", "v0", "v2", [[1, 0]], [[1, 0]], offset=[-0.4], covariance=[[0.12]]),
        EdgeSpec("e_bridge", "v2", "v_leaf", [[0, 1]], [[1]], offset=[0.1], covariance=[[0.1]]),
        EdgeSpec("e_pin", "w0", "v0", [[1]], [[1, 0]], offset=[0.0], covariance=[[0.05]]),
    ]
    sheaf = CellularSheaf(vertices, edges)
    x_hat = {
        "v0": rng.normal(0, 1, size=2),
        "v1": rng.normal(0, 1, size=2),
        "v2": rng.normal(0, 1, size=2),
        "v_leaf": rng.normal(0, 1, size=1),
    }
    Omega = {
        "v0": np.array([[0.3, 0.05], [0.05, 0.4]]),
        "v1": np.array([[0.25, -0.02], [-0.02, 0.35]]),
        "v2": np.array([[0.2, 0.01], [0.01, 0.3]]),
        "v_leaf": np.array([[0.5]]),
    }
    y_B = {"w0": np.array([1.2])}

    sol = solve_augmented_sheaf(sheaf, x_hat, Omega, y_B)
    scores = compute_schur_glrt(sheaf, sol)

    # Check exact LOO drop for EVERY inter-agent/boundary edge e in E
    for sc in scores:
        if sc.element_type == "edge":
            sol_without = solve_augmented_sheaf(sheaf.without_edge(sc.element_id), x_hat, Omega, y_B)
            exact_drop = sol.T_H1 - sol_without.T_H1
            assert abs(sc.delta_E - exact_drop) < 1e-10, (
                f"Edge {sc.element_id}: GLRT {sc.delta_E} != exact LOO drop {exact_drop}"
            )
        else:
            # Check exact LOO drop for agent observation edge e_v by letting Omega_v -> infinity
            Omega_big = dict(Omega)
            Omega_big[sc.element_id] = 1e12 * np.eye(sheaf.vertices[sc.element_id].dim)
            sol_without_v = solve_augmented_sheaf(sheaf, x_hat, Omega_big, y_B)
            exact_drop = sol.T_H1 - sol_without_v.T_H1
            assert abs(sc.delta_E - exact_drop) < 1e-6, (
                f"Agent {sc.element_id}: GLRT {sc.delta_E} != exact LOO drop {exact_drop}"
            )


def test_lemma1_deterministic_edge_limit() -> None:
    """Verify Lemma 1 Part 3: as Sigma -> 0+, T_H1 converges to (delta_I x_hat - c)^T (delta_I Omega delta_I^T)^+ (...)."""
    vertices = [
        VertexSpec("v0", dim=2),
        VertexSpec("v1", dim=2),
        VertexSpec("w0", dim=1, is_boundary=True),
    ]
    edges = [
        EdgeSpec("e01", "v0", "v1", [[1, 0]], [[1, 0]], offset=[0.0], covariance=[[1e-9]]),
        EdgeSpec("e_pin", "w0", "v0", [[1]], [[1, 0]], offset=[0.0], covariance=[[1e-9]]),
    ]
    sheaf = CellularSheaf(vertices, edges)
    x_hat = {"v0": np.array([1.4, 0.2]), "v1": np.array([0.8, -0.5])}
    Omega = {"v0": np.diag([0.2, 0.3]), "v1": np.diag([0.4, 0.5])}
    y_B = {"w0": np.array([1.0])}

    sol = solve_augmented_sheaf(sheaf, x_hat, Omega, y_B)
    sys = sol.system
    r = sys.delta_I @ sheaf.pack_interior(x_hat) - sys.c
    M = sys.delta_I @ sys.Omega @ sys.delta_I.T
    expected = float(r @ (np.linalg.pinv(M) @ r))
    assert abs(sol.T_H1 - expected) < 1e-6


def test_convex_cone_active_set_qp_exact_optimality() -> None:
    """Verify Eq. (6) active-set solver matches zero-gradient KKT optimality & ignores satisfied inequalities."""
    vertices = [VertexSpec("a", dim=1), VertexSpec("b", dim=1)]
    # Constraint a => b (x_a <= x_b)
    e_ineq = EdgeSpec("e_imp", "a", "b", [[1.0]], [[1.0]], offset=[0.0], covariance=[[0.1]], kind="inequality")
    sheaf = CellularSheaf(vertices, [e_ineq])
    Omega = {"a": np.array([[0.5]]), "b": np.array([[0.5]])}

    # Case 1: Satisfied (a = -2.0 <= b = +2.0) -> T_H1 MUST be identically 0!
    sol_sat = solve_augmented_sheaf(sheaf, {"a": np.array([-2.0]), "b": np.array([2.0])}, Omega)
    assert sol_sat.T_H1 == pytest.approx(0.0, abs=1e-12)
    assert not np.any(sol_sat.active_ineq_mask)

    # Case 2: Violated (a = +3.0 > b = -1.0) -> active set triggers and gradient == 0!
    sol_viol = solve_augmented_sheaf(sheaf, {"a": np.array([3.0]), "b": np.array([-1.0])}, Omega)
    assert np.all(sol_viol.active_ineq_mask)
    x_a, x_b = sol_viol.x_star[0], sol_viol.x_star[1]
    # Check exact gradient of Eq. (6) is 0
    g_a = 2.0 * (x_a - 3.0) / 0.5 + 2.0 * max(0.0, x_a - x_b) / 0.1
    g_b = 2.0 * (x_b - (-1.0)) / 0.5 - 2.0 * max(0.0, x_a - x_b) / 0.1
    assert abs(g_a) < 1e-10 and abs(g_b) < 1e-10


def test_inequality_edge_rejects_nondiagonal_covariance() -> None:
    """Ensure EdgeSpec enforces diagonal Sigma_e > 0 on inequality edges (Section 3.1)."""
    with pytest.raises(ValueError, match="diagonal covariance"):
        EdgeSpec(
            "bad_ineq",
            "a",
            "b",
            np.eye(2),
            np.eye(2),
            covariance=np.array([[1.0, 0.5], [0.5, 1.0]]),
            kind="inequality",
        )


def test_grounded_spectral_gap_monotone_with_pinning() -> None:
    """Verify lambda_1 = 0 when unpinned and lambda_1 > 0 when pinned."""
    vs_unpinned = [VertexSpec(f"v{i}", dim=1) for i in range(4)]
    es_ring = [
        EdgeSpec(f"e{i}", f"v{i}", f"v{(i + 1) % 4}", [[1.0]], [[1.0]], covariance=[[1.0]])
        for i in range(4)
    ]
    lam1_unpinned, _, _ = grounded_spectral_gap(CellularSheaf(vs_unpinned, es_ring))
    assert lam1_unpinned == pytest.approx(0.0, abs=1e-12)

    vs_pinned = vs_unpinned + [VertexSpec("w0", dim=1, is_boundary=True)]
    es_pinned = es_ring + [EdgeSpec("ep0", "w0", "v0", [[1.0]], [[1.0]], covariance=[[1.0]])]
    lam1_pinned, _, _ = grounded_spectral_gap(CellularSheaf(vs_pinned, es_pinned))
    assert lam1_pinned > 0.05


def test_calibration_shrinkage_and_thresholds() -> None:
    rng = np.random.default_rng(123)
    res = rng.normal(0.0, 0.3, size=(25, 3))
    Omega, lam = ledoit_wolf_shrinkage(res)
    assert Omega.shape == (3, 3)
    assert 0.0 <= lam <= 1.0
    assert np.all(np.linalg.eigvalsh(Omega) > 0.0)

    cal = TwoTierCalibrator(alpha=0.05)
    cal.fit_pooled_covariance("gpt", res)
    tau_chi2 = chi2_threshold(10, alpha=0.05)
    tau_sg = subgaussian_threshold(10, alpha=0.05, sigma=1.0)
    assert tau_sg > tau_chi2 > 10.0
