# Grounded Belief Sheaves for LLM Multi-Agent Orchestration

[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](https://www.python.org/downloads/)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![SSRN](https://img.shields.io/badge/SSRN-7871378-0066cc.svg)](https://ssrn.com/abstract=7871378)
[![Tests](https://img.shields.io/badge/tests-17%20passed-brightgreen.svg)](#1-installation--verification)

Official open-source codebase and reproducible multi-agent benchmarks for:

> **Grounded Belief Sheaves for Reliable Coordination of Heterogeneous LLM Agents**  
> Po Kin Chan (Independent Researcher) · `davidchanscholar24@link.cuhk.edu.hk`

---

## Overview

**Grounded Belief Sheaves (GBS)**, implemented as a drop-in middleware controller (**GBS-Orch**), is a model-agnostic coordination framework for teams of closed-source and open-weights LLM agents. Operating strictly on structured JSON outputs—without model weights, fine-tuning, or model token output probabilities—it splits the work cleanly between LLM workers and a lightweight mathematical solver:

1. **Structured beliefs anchored to verified tools:** Alongside its regular task response, each LLM worker outputs a compact numeric `belief_vector` representing its local claims, while outputs from any domain-specific deterministic verifier (for example, schema linters, unit tests, database queries, or verified document excerpts) act as immovable ground-truth anchors.
2. **Noise-calibrated contradiction detection (O1):** Models cross-role compatibility as an augmented cellular sheaf and calibrates a global contradiction score (via pooled covariance shrinkage and split-conformal thresholds) to separate genuine conflicts from ordinary LLM extraction noise (Proposition 1).
3. **Unified constraint-and-agent fault localization (O2):** When a genuine contradiction is detected, GBS-Orch halts peer debate and scores both broken cross-role rules and potentially hallucinating agents on a single statistical scale (via an exact leave-one-out generalized likelihood ratio test), calling expensive external verifiers only on the single highest-value target (Theorem 1).
4. **Sycophancy suppression & low token cost (O3):** Grounded tool anchors stabilize multi-round convergence so confident peers cannot pull correct agents into wrong answers (Proposition 2). When only minor drift occurs, GBS-Orch re-prompts only the few disagreeing agents on their conflicting fields—replacing quadratic all-to-all debate with near-linear API call cost.

---

## Preliminary Knowledge

Although *sheaf theory* originates in abstract algebraic topology, **cellular sheaves on graphs**—the variant used in GBS-Orch—reduce entirely to finite-dimensional linear algebra, graph Laplacians, and classical statistics. You do **not** need background in algebraic geometry or category theory to read the paper or use this library. The resources below provide a progressive reading path for the mathematical foundations:

### 1. Linear Algebra & Weighted Least Squares
* **Stephen Boyd & Lieven Vandenberghe**, [*Introduction to Applied Linear Algebra: Vectors, Matrices, and Least Squares*](https://web.stanford.edu/~boyd/vmls/) (Cambridge University Press, 2018; free PDF) — practical foundation for matrix norms, orthogonal projections, and weighted least-squares solves used in the augmented sheaf energy.

### 2. Cellular Sheaves, Cohomology & Grounded Laplacians
* **Jakob Hansen**, [*A Gentle Introduction to Sheaves on Graphs*](https://www.jakobhansen.org/publications/gentleintroduction.pdf) — the shortest and most accessible starting point; builds cellular sheaves, coboundaries, and sheaf Laplacians from undergraduate linear algebra and spectral graph theory alone.
* **Robert Ghrist**, [*Elementary Applied Topology*](https://www2.math.upenn.edu/~ghrist/notes.html) (2014; free PDF chapters) — visually illustrated textbook introducing complexes, homology, cohomology, and cellular sheaves for engineers and scientists.
* **Justin Curry**, [*Sheaves, Cosheaves and Applications*](https://arxiv.org/abs/1303.3255) (PhD thesis, University of Pennsylvania, 2014) — comprehensive reference on cellular sheaves for data fusion and network consistency.
* **Michael Robinson**, *Topological Signal Processing* (Springer, 2014) — applied perspective on using sheaves to detect local-to-global inconsistencies in noisy multi-sensor data.
* **Jakob Hansen & Robert Ghrist**, [*Toward a Spectral Theory of Cellular Sheaves*](https://doi.org/10.1007/s41468-019-00038-7) (*J. Appl. Comput. Topol.*, 2019) and [*Opinion Dynamics on Discourse Sheaves*](https://doi.org/10.1137/20M1341088) (*SIAM J. Appl. Math.*, 2021) — foundational papers on sheaf Laplacians, harmonic extension, and stubborn boundary nodes directly extended by GBS-Orch.
* **Mohammad Pirani & Shreyas Sundaram**, [*On the Smallest Eigenvalue of Grounded Laplacian Matrices*](https://doi.org/10.1109/TAC.2015.2444191) (*IEEE Trans. Autom. Control*, 2016) — grounded spectral-gap analysis underlying the sycophancy stability guarantee (Proposition 2).

### 3. Noise Calibration, Concentration & Conformal Prediction (O1)
* **Roman Vershynin**, [*High-Dimensional Probability: An Introduction with Applications in Data Science*](https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-2.pdf) (Cambridge University Press; free PDF) — clear introduction to sub-Gaussian random vectors and quadratic-form concentration (Hanson–Wright inequality).
* **Daniel Hsu, Sham M. Kakade & Tong Zhang**, [*A Tail Inequality for Quadratic Forms of Subgaussian Random Vectors*](https://doi.org/10.1214/ECP.v17-2079) (*Electron. Commun. Probab.*, 2012) — tail bound for projected quadratic statistics used in Proposition 1.
* **Olivier Ledoit & Michael Wolf**, [*A Well-Conditioned Estimator for Large-Dimensional Covariance Matrices*](https://doi.org/10.1016/S0047-259X(03)00096-4) (*J. Multivariate Anal.*, 2004) — pooled shrinkage covariance estimation used in Tier-1 noise calibration.
* **Anastasios N. Angelopoulos & Stephen Bates**, [*Conformal Prediction: A Gentle Introduction*](https://doi.org/10.1561/2200000101) (*Found. Trends Mach. Learn.*, 2023) — intuitive tutorial on distribution-free split-conformal calibration used for finite-sample false-alarm control.

### 4. Leverage & Leave-One-Out Diagnostics (O2)
* **R. Dennis Cook & Sanford Weisberg**, *Residuals and Influence in Regression* (Chapman & Hall, 1982) — classic text on hat-matrix leverage, studentized residuals, and leave-one-out deletion diagnostics that Theorem 1 generalizes to vector-stalk cellular sheaves via Schur complements.

---

## Headline Results (5 Heterogeneous LLM APIs, *n* = 60 per Benchmark)

Evaluated across five commercial and open-weights endpoints (`gemini-2.5-flash-lite`, `gpt-4.1-nano`, `qwen3-30b-a3b-instruct-2507`, `deepseek-v4-flash`, `glm-4.7-flash`) under strict all-in API token accounting:

| Method | Exp. 1: Contracts<br>Pass / Tools | Exp. 2: Auditing (*ContractNLI*)<br>F1 / Type-I ↓ / Top-1 | Exp. 3: Sycophancy (*MMLU-Pro*)<br>Acc. / Flip ↓ | Avg. Tokens<br>(E1–2) | Avg. Tokens<br>(E1–3) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| All-to-All MAD | 51.7% / 0.00 | 0.27 / **0.067** / 0.0% | 86.7% / 4.2% | 17,901 | 17,823 |
| Long-Context Arbiter | 31.7% / 0.65 | 0.68 / 0.600 / 40.0% | — | 5,798 | — |
| Pairwise NLI Checker | 31.7% / 0.70 | 0.70 / 0.800 / 13.3% | — | 6,361 | — |
| Structured Symbolic / MAX-SAT | 90.0% / 1.55 | 0.67 / 1.000 / 33.3% | — | **5,149** | — |
| **GBS-Orch (Proposed)** | **95.0%** / 1.15 | **0.97** / **0.067** / **100.0%** | **100.0%** / **0.0%** | 6,967 | **6,278** (−64.8% vs. MAD) |

<sub>*Notes (matching Table 1 of the paper):* Exp. 1 **Tools** reports mean verification calls over the 40 faulty instances (MAD invokes no tools; Arbiter and Pairwise NLI invoke fewer only by missing most faults; GBS-Orch's `1.15` is lowest among fault-resolving methods). Exp. 3 GBS-Orch reports the pinned operating point (`|B|/|V| ≥ 0.33`, `|B| ≥ 2`); `—` marks single-shot baselines that do not undergo multi-round peer debate. Token means are split into matched Exp. 1–2 averages (all methods) and Exp. 1–3 averages (debate-applicable methods).</sub>

* **Exp. 1 (OpenAPI 3.0 Contracts):** Exact nominal false-alarm control (`Type-I = 0.050` at $`\alpha = 0.05`$) with `80.0%` edge Top-1 and `65.0%` agent Top-1 localization.
* **Exp. 2 (Partitioned ContractNLI):** `0.97` cyclic F1 and `100.0%` (`30/30`) top-1 fault localization across noisy legal prose (`p = 0.0002` vs. all baselines).
* **Exp. 3 (MMLU-Pro Sycophancy Sweep):** Increasing boundary pinning lifts $`\lambda_1(\bar{L}_{II})`$ from `0.000` (`15.0%` Acc, `36.1%` flips) to `0.343–0.641` (`100.0%` Acc, `0.0%` flips).

---

## Repository Structure

```text
gbs-orch/
├── belief_sheaves/                  # Core Python library (NumPy / SciPy)
│   ├── sheaf.py                     # Augmented Dirichlet-pinned cellular sheaf (Eq. 1–6)
│   ├── solver.py                    # Cholesky solver, convex-cone active-set QP, Schur GLRT, spectral gap
│   ├── calibration.py               # Ledoit–Wolf pooled shrinkage, chi^2/HKZ/F & split-conformal thresholds
│   ├── llm_client.py                # Provider-agnostic JSON clients (OpenAI-compatible/Anthropic/Gemini/Mock)
│   ├── orchestrator.py              # GBS-Orch closed-loop controller (Algorithm 1) & ablation switches
│   └── baselines.py                 # All-to-All MAD, Long-Context Arbiter, Pairwise NLI, Structured MAX-SAT
├── experiments/                     # Objective-aligned benchmark suite (Section 5)
│   ├── synthetic_verify.py          # Monte Carlo verification of Propositions 1–2 & Theorem 1
│   ├── exp1_openapi_contracts.py    # Exp. 1: 5-agent OpenAPI 3.0 Contract Reconciliation (O1, O2)
│   ├── exp2_contractnli.py          # Exp. 2: Partitioned ContractNLI Legal Auditing (O1, O2)
│   ├── exp3_mmlu_sycophancy.py      # Exp. 3: MMLU-Pro Peacemaker/Troublemaker Pinning Sweep (O3)
│   ├── live_runner.py               # Concurrent live multi-vendor API runner + bootstrap CI & LaTeX export
│   └── run_all.py                   # Offline synthetic + dry-run benchmark CLI
├── tests/                           # 17 mathematical & end-to-end pytest unit tests
├── results/journal_5models/         # Live 5-vendor experiment logs, summaries & bootstrap CIs (n=60)
├── lean_proofs/                     # Additional Lean 4 + Mathlib verification (supplementary; not part of paper)
└── colab/                           # Google Colab notebook (run_sheaf_orch_colab.ipynb)
```

---

## Quick Start

### 1. Installation & Verification

**Using `pip`:**
```bash
pip install -e ".[datasets,dev]"
# Optional: install LLM provider SDKs (openai, anthropic, google-genai)
pip install -e ".[llm]"

pytest -v
```

**Or using `uv`:**
```bash
uv sync --extra datasets --extra dev
uv run pytest -v
```

---

### 2. Practical Usage (Python API)

`belief-sheaves` can be used either as a **standalone mathematical consistency & fault-localization check** inside an existing multi-agent stack (LangGraph, CrewAI, AutoGen, or custom pipelines) or as a **full closed-loop middleware controller** (`GBS-Orch`).

#### Example A: Standalone Contradiction Check & Fault Localization

Drop this into any workflow where specialized agents already emit numeric or log-odds JSON beliefs (`+3.5` strongly true, `-3.5` strongly false, `0.0` uncertain):

```python
import numpy as np
from belief_sheaves import (
    CellularSheaf,
    EdgeSpec,
    VertexSpec,
    chi2_threshold,
    compute_schur_glrt,
    solve_augmented_sheaf,
)

# 1. Define heterogeneous agent roles (interior vertices I) and pinned verifiers (boundary B)
vertices = [
    VertexSpec("security", dim=2, field_names=("ttl", "retries")),
    VertexSpec("backend",  dim=2, field_names=("ttl", "cache_ttl")),
    VertexSpec("database", dim=2, field_names=("cache_ttl", "retries")),
    VertexSpec("linter",   dim=1, is_boundary=True, field_names=("ttl",)),
    VertexSpec("qa_test",  dim=1, is_boundary=True, field_names=("cache_ttl",)),
]

# 2. Define cross-role interface constraints (F_target @ x_target - F_source @ x_source = offset)
#    Use kind="inequality" for directional constraints (F_source @ x_source - F_target @ x_target <= offset).
edges = [
    EdgeSpec("e_sec_be",    "security", "backend",  F_source=[[1, 0]], F_target=[[1, 0]], covariance=25.0),
    EdgeSpec("e_be_db",     "backend",  "database", F_source=[[0, 1]], F_target=[[1, 0]], covariance=25.0),
    EdgeSpec("e_sec_db",    "security", "database", F_source=[[0, 1]], F_target=[[0, 1]], covariance=0.25),
    EdgeSpec("e_pin_ttl",   "linter",   "security", F_source=[[1]],    F_target=[[1, 0]], covariance=1.0),
    EdgeSpec("e_pin_cache", "qa_test",  "backend",  F_source=[[1]],    F_target=[[0, 1]], covariance=1.0),
]
sheaf = CellularSheaf(vertices, edges)

# 3. Plug in Round-0 JSON readouts from LLM agents + pinned ground-truth tool outputs
x_hat = {
    "security": np.array([300.0, 3.0]),
    "backend":  np.array([300.0, 120.0]),
    "database": np.array([240.0, 9.0]),   # hallucinated cache_ttl & retries
}
Omega = {
    "security": np.diag([25.0, 0.25]),
    "backend":  np.diag([25.0, 25.0]),
    "database": np.diag([25.0, 0.25]),
}
y_B = {"linter": np.array([300.0]), "qa_test": np.array([120.0])}

# 4. Solve (<1 ms) and test for a statistically significant contradiction
res = solve_augmented_sheaf(sheaf, x_hat, Omega, y_B)
tau = chi2_threshold(res.q_tilde, alpha=0.05)
print(f"T_H1 = {res.T_H1:.2f} vs tau_0.05 = {tau:.2f} | obstructed = {res.T_H1 > tau}")

# 5. Rank both constraints (E) and agents (E_obs) on the unified Schur-complement GLRT scale
scores = compute_schur_glrt(sheaf, res, include_agents=True)
for s in scores[:3]:
    print(f"  {s.element_type:5s} {s.element_id:12s} | Delta_E={s.delta_E:.2f} | score/cost={s.score_per_cost:.2f}")
```

Output:
```text
T_H1 = 330.57 vs tau_0.05 = 11.07 | obstructed = True
  agent database     | Delta_E=330.57 | score/cost=330.57
  edge  e_be_db      | Delta_E=282.57 | score/cost=282.57
  edge  e_pin_cache  | Delta_E=90.57  | score/cost=90.57
```

#### Example B: Closed-Loop `GBS-Orch` with Live Heterogeneous LLM APIs & Tool Verifiers

Wire any OpenAI-compatible, Anthropic, or Gemini clients into `GroundedSheafOrch` with an external `verifier` callback triggered only in Case C, then hand the locked reconciled values to your final synthesizer:

```python
import os
import numpy as np
from belief_sheaves import CellularSheaf, EdgeSpec, TwoTierCalibrator, VertexSpec
from belief_sheaves.llm_client import LiveLLMAgent, OpenAICompatibleClient
from belief_sheaves.orchestrator import (
    GroundedSheafOrch,
    OrchestratorConfig,
    VerificationOutcome,
)

# 1. Connect heterogeneous LLM endpoints (any OpenAI-compatible API / gateway, or Anthropic/Gemini SDK)
base_url = os.environ.get("LLM_BASE_URL", "https://api.openai.com/v1")
api_key = os.environ["LLM_API_KEY"]

gpt_client = OpenAICompatibleClient(
    model="openai/gpt-4.1-nano", api_key=api_key, base_url=base_url, model_family="gpt"
)
qwen_client = OpenAICompatibleClient(
    model="qwen/qwen3-30b-a3b-instruct-2507", api_key=api_key, base_url=base_url, model_family="qwen"
)

# 2. Define coordination graph (I = LLM agents, B = pinned deterministic verifier)
vertices = [
    VertexSpec("security", dim=1, field_names=("ttl",), model_family="gpt"),
    VertexSpec("backend",  dim=1, field_names=("ttl",), model_family="qwen"),
    VertexSpec("linter",   dim=1, is_boundary=True, field_names=("ttl",)),
]
edges = [
    EdgeSpec("e_ttl", "security", "backend", F_source=[[1]], F_target=[[1]], covariance=25.0),
    EdgeSpec("e_pin", "linter", "security",  F_source=[[1]], F_target=[[1]], covariance=1.0),
]
sheaf = CellularSheaf(vertices, edges)

# 3. Wrap each interior role with its private context slice (never shared globally)
agents = {
    "security": LiveLLMAgent(
        agent_id="security",
        client=gpt_client,
        field_names=("ttl",),
        private_context="Auth policy: JWT access tokens expire in 5 minutes (300 seconds).",
        task_instruction="Extract ttl in seconds.",
    ),
    "backend": LiveLLMAgent(
        agent_id="backend",
        client=qwen_client,
        field_names=("ttl",),
        private_context="Gateway YAML: session_timeout_ms: 600000.",
        task_instruction="Extract ttl in seconds.",
    ),
}

# 4. External deterministic tool callback triggered ONLY in Case C on the top GLRT target
def run_verifier(elem_type, elem_id, sheaf, solve_res):
    # Replace with your real unit test, schema linter, SQL lookup, or human review
    return VerificationOutcome(
        element_type=elem_type,
        element_id=elem_id,
        was_corrupted=True,
        verified_agent_value=np.array([300.0]),  # pinned into hard boundary B
        notes="Integration test confirmed canonical ttl = 300 s.",
    )

# 5. (Optional) Calibrate per-model noise & split-conformal cutoff on 15-30 consistent runs
calibrator = TwoTierCalibrator(alpha=0.05)
# calibrator.fit_pooled_covariance("gpt", gpt_residuals)
# calibrator.fit_pooled_covariance("qwen", qwen_residuals)
# calibrator.fit_conformal_threshold(null_T_H1_scores)

# 6. Run closed-loop coordination (Case A accept / Case B top-k sync / Case C verify & pin)
orch = GroundedSheafOrch(
    calibrator=calibrator,
    config=OrchestratorConfig(max_rounds=3, top_k_sync=2, alpha=0.05),
)
report = orch.run(
    sheaf=sheaf,
    agents=agents,
    y_B_init={"linter": np.array([300.0])},
    verifier=run_verifier,
)

# 7. Hand locked reconciled values to your final synthesizer (or escalate if abstained)
if report.status == "abstained":
    print("Escalate unresolved conflict:", report.first_localized, f"T_H1={report.final_T_H1:.2f}")
else:
    print("Verified state:", report.x_star_by_agent, "| Pinned:", report.y_B_final)
    print("Tool calls / All-in tokens:", report.tool_calls_used, "/", report.tokens.total)
```

*(For offline development without API calls, swap `LiveLLMAgent` with `MockStochasticAgent` from `belief_sheaves.llm_client`.)*

---

### 3. Reproducing the Paper Benchmarks

> **Inspecting archived results without API keys:** All per-instance live logs (`exp1_live.jsonl`, `exp2_live.jsonl`, `exp3_live.jsonl`), aggregated metrics with 95% bootstrap CIs and paired permutation *p*-values (`live_summary.json`), and auto-generated LaTeX tables (`paper_tables.tex`) are archived directly in [`results/journal_5models/`](results/journal_5models/).

#### Offline Synthetic Verification & Dry-Run
```bash
uv run python -m experiments.run_all \
  --data-dir /path/to/datasets \
  --out-dir results/dry_run
```

#### Live 5-Vendor Experiments (Section 5)
Set `LLM_API_KEY` (and optionally `--base-url` for your OpenAI-compatible gateway) and run:

```bash
# 1. Smoke test API connectivity
LLM_API_KEY="..." uv run python -m experiments.live_runner \
  --data-dir /path/to/datasets \
  --exp smoke

# 2. Full 5-vendor benchmark suite (n_cal = 15, n = 60 per benchmark)
LLM_API_KEY="..." uv run python -m experiments.live_runner \
  --data-dir /path/to/datasets \
  --out-dir results/journal_5models \
  --models \
    gemini=google/gemini-2.5-flash-lite \
    gpt=openai/gpt-4.1-nano \
    qwen=qwen/qwen3-30b-a3b-instruct-2507 \
    deepseek=deepseek/deepseek-v4-flash \
    glm=z-ai/glm-4.7-flash \
  --exp all --n-cal 15 --n-exp1 60 --n-exp2 60 --n-exp3 60 --max-workers 8
```

Public datasets expected under `--data-dir`:
* `exp1_openapi_contracts/openapi-directory-main.zip` — [APIs.guru OpenAPI Directory](https://github.com/APIs-guru/openapi-directory)
* `exp2_contractnli/contract-nli.zip` — [ContractNLI](https://stanfordnlp.github.io/contract-nli/) (Koreeda & Manning, EMNLP 2021)
* `exp3_mmlu_pro/test-00000-of-00001.parquet` — [MMLU-Pro](https://huggingface.co/datasets/TIGER-Lab/MMLU-Pro) (Wang et al., NeurIPS 2024)

---

## Additional Formal Proof Verification (Lean 4 — Supplementary, Not Part of Paper)

> **Note:** This Lean 4 formalization is an **additional supplementary artifact** hosted in this repository and is **not part of the paper** (the paper itself is self-contained with complete analytical proofs in Appendix B).

As an independent cross-check beyond the paper's analytical proofs and empirical validation, the theorem, propositions, and supporting lemma (**Lemma B.1**, **Proposition 1**, **Theorem 1**, and **Proposition 2**) have also been verified in **Lean 4** (`v4.37.1`) with **Mathlib** under [`lean_proofs/`](lean_proofs/), developed using the AI-assisted formal proofs framework [**cogentic-kilo**](https://github.com/hisopika71199191/cogentic-kilo).

All modules build cleanly with zero `sorry` and depend exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

| Paper Result | Lean 4 Module | Scope |
| :--- | :--- | :--- |
| **Lemma B.1** (Augmented Sheaf Limits) | `LeanProofs.Lemma1` | Full-rank positivity, $`\widetilde{q} = m_E`$, $`\omega \to \infty`$ & $`\epsilon \to 0^+`$ limits, algebraic $`\chi^2`$ rank core |
| **Proposition 1** ($`H^1`$ Obstruction Detection) | `LeanProofs.Prop1` | Whitened projector, noncentral $`\chi^2`$ MGF, sub-Gaussian power reduction, $`F_{\widetilde{q},\nu}`$ law & conformal control |
| **Theorem 1** (Schur-Complement GLRT) | `LeanProofs.Theorem1` | Schur positivity/range, exact leave-one-out drop $`\Delta E_{\tilde{e}}`$, observation specialization, GLRT & leverage blind spot |
| **Proposition 2** (Sycophancy Stability) | `LeanProofs.Prop2` | $`\mathcal{F}_t`$-adapted pinned contraction bound, unpinned quadratic drift & zero-disagreement characterization |

To reproduce the Lean 4 build locally:

```bash
cd lean_proofs
lake build
```

See [`lean_proofs/VERIFICATION_REPORT.md`](lean_proofs/VERIFICATION_REPORT.md) for the full theorem-by-theorem mapping, axiom audit, and Mathlib scope notes.

---

## Citation

If you use this codebase or paper in your research, please cite:

```bibtex
@article{chan2026grounded,
  author  = {Chan, Po Kin},
  title   = {Grounded Belief Sheaves for Reliable Coordination of Heterogeneous {LLM} Agents},
  journal = {SSRN Electronic Journal},
  year    = {2026},
  url     = {https://ssrn.com/abstract=7871378}
}
```

---

## Contact

Po Kin Chan — `davidchanscholar24@link.cuhk.edu.hk`
