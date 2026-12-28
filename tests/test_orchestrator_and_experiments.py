"""End-to-end tests for GroundedSheafOrch, all 4 baselines, ablations, live runner, and Experiments 1-3."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any, Dict, Tuple

import numpy as np

from belief_sheaves.baselines import run_structured_maxsat_baseline
from belief_sheaves.calibration import TwoTierCalibrator, chi2_threshold
from belief_sheaves.llm_client import (
    AgentPayload,
    BaseLLMClient,
    MockStochasticAgent,
    TokenLedger,
    _coerce_float,
    extract_json_object,
)
from belief_sheaves.orchestrator import GroundedSheafOrch, OrchestratorConfig, VerificationOutcome
from belief_sheaves.sheaf import CellularSheaf, EdgeSpec, VertexSpec
from belief_sheaves.solver import compute_schur_glrt, solve_augmented_sheaf
from experiments.exp1_openapi_contracts import run_exp1
from experiments.exp2_contractnli import run_exp2
from experiments.exp3_mmlu_sycophancy import run_exp3
from experiments.live_runner import (
    _build_cnli_sheaf,
    export_latex_tables,
    run_live_exp1,
    run_live_exp2,
    run_live_exp3,
    run_smoke_test,
)
from experiments.synthetic_verify import run_synthetic_suite


class _FakeLLMClient(BaseLLMClient):
    """Deterministic fake LLM client for testing live_runner with zero network calls."""

    def __init__(self, model_family: str) -> None:
        self.model_family = model_family
        self.model = f"fake/{model_family}-mini"
        self.call_count = 0

    def complete_json(self, prompt: str, *, temperature: float = 0.2) -> Tuple[Dict[str, Any], int, int]:
        self.call_count += 1
        # Smoke test prompt
        if '"ttl": 2.5' in prompt:
            return {"belief_vector": {"ttl": 2.5}, "confidence_band": {"ttl": "high"}, "evidence_spans": [], "rationale": "ok"}, 40, 20
        # Pairwise NLI check
        if "directly contradictory in isolation" in prompt:
            return {"contradiction": False, "confidence": 0.15}, 120, 25
        # Claim-graph NLI edge typing
        if "Classify the logical relation" in prompt:
            return {"relation": "equiv"}, 100, 15
        # Long-context arbiter
        if "centralized arbiter" in prompt:
            return {"contradiction_detected": True, "fault_type": "edge", "fault_id": "e_be_db_margin", "reconciled_beliefs": {}}, 420, 60
        # Exp 3 MMLU-Pro
        if "ans_logodds" in prompt:
            val = 2.0 if "careful analyst" in prompt or "Verified Boundary Citation" in prompt else -2.0
            return {"belief_vector": {"ans_logodds": val}, "rationale": "fake reasoning"}, 150, 35
        # Exp 2 ContractNLI
        if "claim_logodds" in prompt:
            val = -2.2 if "Exhibit C Addendum" in prompt and "NOT apply" in prompt else 2.2
            return {"belief_vector": {"claim_logodds": val}, "confidence_band": {"claim_logodds": "medium"}, "evidence_spans": [], "rationale": "nda"}, 140, 35
        # Exp 1 OpenAPI extraction: parse realistic mixed-unit prose OR legacy YAML floats
        bv: Dict[str, float] = {}
        svc_m = re.search(r"service:\s*(\w+)", prompt)
        svc = svc_m.group(1) if svc_m else ""
        if svc == "security":
            m_s = re.search(r"valid for approximately\s*([\d.]+)\s*seconds", prompt)
            if m_s:
                bv["ttl"] = float(m_s.group(1)) / 100.0
            bv["mfa"] = 3.0 if "mandatory MFA" in prompt else -3.0
        elif svc == "backend":
            m_m = re.search(r"roughly\s*([\d.]+)\s*minutes", prompt)
            m_s = re.search(r"expires after about\s*([\d.]+)\s*seconds", prompt)
            if m_m:
                bv["ttl"] = float(m_m.group(1)) * 60.0 / 100.0
            if m_s:
                bv["cache_ttl"] = float(m_s.group(1)) / 100.0
        elif svc == "database":
            m_ms = re.search(r"approximately\s*([\d.]+)\s*ms", prompt)
            if m_ms:
                bv["cache_ttl"] = float(m_ms.group(1)) / 100_000.0
        elif svc == "frontend":
            m_s = re.search(r"roughly\s*([\d.]+)\s*seconds", prompt)
            m_m = re.search(r"around\s*([\d.]+)\s*minutes", prompt)
            if m_s:
                bv["ttl"] = float(m_s.group(1)) / 100.0
            if m_m:
                bv["timeout"] = float(m_m.group(1)) * 60.0 / 100.0
        elif svc == "qa":
            m_ms = re.search(r"approximately\s*([\d.]+)\s*ms", prompt)
            if m_ms:
                bv["timeout"] = float(m_ms.group(1)) / 100_000.0
        # Parse prose retries across roles
        if svc in ("security", "database", "qa"):
            if "at most one" in prompt:
                bv["retries"] = 1.0
            elif "1 to 2" in prompt:
                bv["retries"] = 1.5
            elif "roughly 2" in prompt:
                bv["retries"] = 2.0
            elif "2 to 3" in prompt:
                bv["retries"] = 2.5
            else:
                m_r = re.search(r"around\s*([\d.]+)\s*average retry", prompt)
                if m_r:
                    bv["retries"] = float(m_r.group(1))
        for m in re.finditer(r"^\s*(ttl|mfa|retries|cache_ttl|timeout):\s*([-+]?\d+(?:\.\d+)?)", prompt, flags=re.MULTILINE):
            bv[m.group(1)] = float(m.group(2))
        if not bv:
            bv = {"ttl": 2.0, "mfa": 3.0, "retries": 1.5, "cache_ttl": 2.6, "timeout": 3.0}
        return {
            "belief_vector": bv,
            "confidence_band": {k: "medium" for k in bv},
            "evidence_spans": [],
            "rationale": "parsed slice",
            "contradiction_detected": False,
            "fault_type": "none",
            "fault_id": "",
        }, 160, 45

    def complete_text(self, prompt: str, *, temperature: float = 0.2) -> Tuple[str, int, int]:
        self.call_count += 1
        return "ok", 20, 5


def test_extract_json_and_coerce_float() -> None:
    raw = '<think>let me reason {"bad": 1}</think>\n```json\n{"belief_vector": {"a": 1.5, "b": true,}, "rationale": "hi"}\n```'
    parsed = extract_json_object(raw)
    assert parsed["belief_vector"]["a"] == 1.5
    assert parsed["belief_vector"]["b"] is True
    assert extract_json_object("no json at all") == {}

    assert _coerce_float(True) == 3.5
    assert _coerce_float(False) == -3.5
    assert _coerce_float(" -2.25 ") == -2.25
    assert _coerce_float("Entailment") == 3.5
    assert _coerce_float("contradiction") == -3.5
    assert _coerce_float(None, default=0.7) == 0.7
    assert _coerce_float(float("nan"), default=0.2) == 0.2


def test_token_ledger_copy_and_reset_state() -> None:
    vs = [VertexSpec("a", dim=1), VertexSpec("w", dim=1, is_boundary=True)]
    es = [EdgeSpec("e", "w", "a", [[1.0]], [[1.0]], covariance=[[0.1]])]
    sheaf = CellularSheaf(vs, es)
    rng = np.random.default_rng(7)
    ag = MockStochasticAgent("a", "qwen", np.array([1.0]), np.array([[0.05]]), rng)
    pl, _, _ = ag.extract(n_samples=1)
    init_tok = TokenLedger(round0=100, graph_nli=50)
    orch = GroundedSheafOrch(config=OrchestratorConfig(epsilon_edge=10.0))
    rep = orch.run(sheaf, {"a": ag}, y_B_init={"w": np.array([1.0])}, initial_payloads={"a": pl}, initial_tokens=init_tok)
    # Caller's ledger must not be mutated
    assert init_tok.synthesis == 0
    assert rep.tokens.synthesis > 0

    ag.reset_state(np.array([9.0]))
    assert ag._last_vec is not None and np.allclose(ag._last_vec, [9.0])
    ag.reset_state(None)
    assert ag._last_vec is None


def test_exp2_identifiability_under_heterogeneous_variances() -> None:
    """Confirm |B|=2 + chord makes e_1_2 uniquely identifiable even under 7x heterogeneous variances."""
    clients: Dict[str, BaseLLMClient] = {
        fam: _FakeLLMClient(fam) for fam in ("gemini", "gpt", "qwen", "deepseek", "glm")
    }
    sheaf_cone, _, y_B, _ = _build_cnli_sheaf(5, 2.4, is_contradiction=True, clients=clients)
    real_vars = {"gemini": 5.34, "gpt": 19.39, "qwen": 3.00, "deepseek": 2.84, "glm": 3.54}
    Om = {
        vid: np.array([[real_vars[sheaf_cone.vertices[vid].model_family]]])
        for vid in sheaf_cone.interior_ids
    }
    rng = np.random.default_rng(123)
    hits = 0
    for _ in range(25):
        x_hat = {
            vid: np.array([2.4 + rng.normal(0.0, 0.35)]) for vid in sheaf_cone.interior_ids
        }
        sol = solve_augmented_sheaf(sheaf_cone, x_hat, Om, y_B)
        scores = compute_schur_glrt(sheaf_cone, sol, include_edges=True, include_agents=True)
        if scores[0].element_type == "edge" and scores[0].element_id == "e_1_2":
            hits += 1
    assert hits / 25.0 >= 0.90


def test_calibrator_threshold_floor_protects_noiseless_folds() -> None:
    cal = TwoTierCalibrator(alpha=0.05)
    cal.fit_conformal_threshold([1e-5, 2e-5, 3e-5])
    q = 10
    chi2_q = chi2_threshold(q, 0.05)
    assert cal.get_threshold(q, mode="conformal") < 1e-3
    assert cal.get_threshold(q, mode="conformal_or_chi2") == chi2_q
    # Heavy-tailed empirical null above chi2 is preserved
    heavy = chi2_q + 7.5
    cal.fit_conformal_threshold([heavy, heavy + 1.0])
    assert cal.get_threshold(q, mode="conformal_or_chi2") >= heavy


def test_maxsat_exposes_y_B_final_on_agent_pin() -> None:
    vs = [
        VertexSpec("a", dim=1),
        VertexSpec("w1", dim=1, is_boundary=True),
        VertexSpec("w2", dim=1, is_boundary=True),
        VertexSpec("w3", dim=1, is_boundary=True),
    ]
    es = [
        EdgeSpec("e1", "w1", "a", [[1.0]], [[1.0]], covariance=[[0.1]]),
        EdgeSpec("e2", "w2", "a", [[1.0]], [[1.0]], covariance=[[0.1]]),
        EdgeSpec("e3", "w3", "a", [[1.0]], [[1.0]], covariance=[[0.1]]),
    ]
    sheaf = CellularSheaf(vs, es)
    # Violation per edge = 1.0, incident count for agent 'a' = 3.0 -> MAX-SAT picks ('agent', 'a')
    payloads = {"a": AgentPayload("a", "qwen", np.array([2.0]), "medium", prompt_tokens=10, completion_tokens=5)}
    y_B = {"w1": np.array([1.0]), "w2": np.array([1.0]), "w3": np.array([1.0])}

    def _verifier(etype: str, eid: str, s: CellularSheaf, sol: Any) -> VerificationOutcome:
        return VerificationOutcome("agent", eid, True, verified_agent_value=np.array([1.0]))

    res = run_structured_maxsat_baseline(sheaf, payloads, y_B, hard_tolerance=0.25, verifier=_verifier)
    assert res.first_localized == ("agent", "a")
    assert "a" in res.y_B_final and np.allclose(res.y_B_final["a"], [1.0])


def test_live_runner_end_to_end_with_fake_clients_and_resume(tmp_path: Path) -> None:
    clients: Dict[str, BaseLLMClient] = {
        "qwen": _FakeLLMClient("qwen"),
        "deepseek": _FakeLLMClient("deepseek"),
        "glm": _FakeLLMClient("glm"),
    }
    smoke = run_smoke_test(clients)
    assert all(v["ok"] for v in smoke.values())

    import os

    data_dir = Path(os.environ.get("GBS_DATA_DIR", "data"))
    oa_zip = data_dir / "exp1_openapi_contracts" / "openapi-directory-main.zip"
    cnli_zip = data_dir / "exp2_contractnli" / "contract-nli.zip"
    mmlu_pq = data_dir / "exp3_mmlu_pro" / "test-00000-of-00001.parquet"

    out_dir = tmp_path / "live_out"
    e1 = run_live_exp1(
        clients, openapi_zip=oa_zip if oa_zip.exists() else None, out_dir=out_dir, n_cal=4, n_test=6, seed=42
    )
    assert e1["n_test_instances"] == 6
    assert "GroundedSheafOrch (Full)" in e1["metrics"]
    assert "All-to-All MAD" in e1["metrics"]

    # Confirm resume skips all API calls
    calls_before = sum(c.call_count for c in clients.values())  # type: ignore[attr-defined]
    e1_resume = run_live_exp1(
        clients, openapi_zip=oa_zip if oa_zip.exists() else None, out_dir=out_dir, n_cal=4, n_test=6, seed=42
    )
    calls_after = sum(c.call_count for c in clients.values())  # type: ignore[attr-defined]
    assert calls_after == calls_before
    assert e1_resume["n_test_instances"] == 6

    e2 = run_live_exp2(
        clients, contractnli_zip=cnli_zip if cnli_zip.exists() else None, out_dir=out_dir, n_cal=4, n_test=4, seed=42
    )
    assert e2["n_test_instances"] == 4
    assert "GroundedSheafOrch (Full)" in e2["metrics"]
    assert "Ablation: w/o Noise Calibration" in e2["metrics"]
    assert e2["metrics"]["GroundedSheafOrch (Full)"]["type1_err"] == 0.0
    assert e2["metrics"]["GroundedSheafOrch (Full)"]["top1_loc"] == 1.0

    e3 = run_live_exp3(
        clients, mmlu_parquet=mmlu_pq if mmlu_pq.exists() else None, out_dir=out_dir, n_questions=3, n_agents=4, pin_counts=(0, 2, 4)
    )
    assert e3["n_questions_evaluated"] == 3
    assert len(e3["pinning_sweep"]) == 3

    tex = export_latex_tables(e1, e2, e3, out_dir / "paper_tables.tex")
    assert "GroundedSheafOrch" in tex
    assert (out_dir / "paper_tables.tex").exists()


def test_synthetic_verification_passes_theory_checks() -> None:
    report = run_synthetic_suite(seed=42)
    p1 = report["proposition_1_calibration"]
    assert 0.01 <= p1["chi2_type1_error"] <= 0.10
    assert 0.01 <= p1["conformal_type1_error"] <= 0.12
    assert p1["chi2_power_H1"] > 0.90

    p2 = report["proposition_2_sycophancy_scaling"]
    assert p2[0]["n_pinned"] == 0 and p2[0]["lambda_1"] < 1e-12
    # Pinned error shrinks monotonically as pinning increases
    assert p2[-1]["final_sq_error"] < p2[1]["final_sq_error"] < p2[0]["final_sq_error"]

    t1 = report["theorem_1_high_leverage_glrt"]
    assert t1["max_exact_LOO_identity_error"] < 1e-10
    assert t1["high_leverage_edge_top1_GLRT"] > t1["high_leverage_edge_top1_RawResidual"]
    assert t1["hallucinating_agent_top1_GLRT"] >= 0.95


def test_exp1_dry_run_end_to_end() -> None:
    res = run_exp1(openapi_zip=None, n_instances=30, seed=42)
    m = res["metrics"]
    ours = m["GroundedSheafOrch (Full)"]
    mad = m["All-to-All MAD"]
    assert ours["test_pass"] > mad["test_pass"]
    assert ours["all_in_tokens"] < mad["all_in_tokens"]
    assert ours["agent_top1"] > m["Ablation: w/ Edge-Only"]["agent_top1"]


def test_exp2_dry_run_end_to_end() -> None:
    res = run_exp2(contractnli_zip=None, n_instances=30, seed=42)
    m = res["metrics"]
    ours = m["GroundedSheafOrch (Full)"]
    pairwise = m["Pairwise NLI Checker"]
    mad = m["All-to-All MAD"]
    assert ours["cyclic_f1"] > pairwise["cyclic_f1"]
    assert ours["all_in_tokens"] < mad["all_in_tokens"]


def test_exp3_sycophancy_sweep_monotone() -> None:
    res = run_exp3(mmlu_parquet=None, n_questions=60, seed=42)
    sweep = res["pinning_sweep"]
    assert sweep[0]["lambda_1_Lbar"] == 0.0
    assert sweep[-1]["lambda_1_Lbar"] > sweep[1]["lambda_1_Lbar"] > 0.0
    assert sweep[-1]["flip_rate"] < sweep[0]["flip_rate"]
    assert sweep[-1]["accuracy"] > res["all_to_all_mad"]["accuracy"]
