"""Unified CLI runner for synthetic verification and Experiments 1-3.

Usage:
    python -m experiments.run_all --data-dir /path/to/datasets --out-dir results/dry_run
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict, Optional

from experiments.exp1_openapi_contracts import run_exp1
from experiments.exp2_contractnli import run_exp2
from experiments.exp3_mmlu_sycophancy import run_exp3
from experiments.synthetic_verify import run_synthetic_suite


def format_markdown_summary(results: Dict[str, Any]) -> str:
    lines = ["# Grounded Belief Sheaves — Experiment Runner Summary", ""]

    syn = results["synthetic"]
    p1 = syn["proposition_1_calibration"]
    t1 = syn["theorem_1_high_leverage_glrt"]
    lines.append("## 0. Synthetic Mathematical Verification")
    lines.append(
        f"- **Prop. 1 Calibration (q={p1['q_tilde']}, alpha={p1['nominal_alpha']}):** "
        f"chi2 Type-I={p1['chi2_type1_error']:.3f}, Conformal Type-I={p1['conformal_type1_error']:.3f}, "
        f"Power={p1['conformal_power_H1']:.3f}"
    )
    lines.append(
        f"- **Thm. 1 High-Leverage GLRT:** max |LOO error|={t1['max_exact_LOO_identity_error']:.2e}, "
        f"Bottleneck Edge Top-1: GLRT={t1['high_leverage_edge_top1_GLRT']:.3f} vs Raw={t1['high_leverage_edge_top1_RawResidual']:.3f}, "
        f"Agent Top-1: GLRT={t1['hallucinating_agent_top1_GLRT']:.3f} vs Raw={t1['hallucinating_agent_top1_RawResidual']:.3f}"
    )
    lines.append("")

    lines.append("## 1. Experiment 1 — Software Contract Reconciliation (O1, O2)")
    lines.append("| Method | Type-I Err. | Edge Top-1 | Agent Top-1 | Test Pass | Tool Calls | All-In Tokens |")
    lines.append("| :--- | :---: | :---: | :---: | :---: | :---: | :---: |")
    for m, d in results["exp1"]["metrics"].items():
        lines.append(
            f"| {m} | {d['type1_err']:.3f} | {d['edge_top1']:.3f} | {d['agent_top1']:.3f} | "
            f"{d['test_pass']:.3f} | {d['tool_calls']:.2f} | {d['all_in_tokens']:.0f} |"
        )
    lines.append("")

    lines.append("## 2. Experiment 2 — Partitioned Legal Auditing on ContractNLI (O1, O2)")
    lines.append("| Method | Cyclic F1 | Type-I Err. | Top-1 Loc. | All-In Tokens |")
    lines.append("| :--- | :---: | :---: | :---: | :---: |")
    for m, d in results["exp2"]["metrics"].items():
        lines.append(
            f"| {m} | {d['cyclic_f1']:.3f} | {d['type1_err']:.3f} | {d['top1_loc']:.3f} | {d['all_in_tokens']:.0f} |"
        )
    lines.append("")

    lines.append("## 3. Experiment 3 — Sycophancy Stress Test on MMLU-Pro (O3)")
    mad = results["exp3"]["all_to_all_mad"]
    lines.append(f"- **All-to-All MAD:** Accuracy={mad['accuracy']:.3f}, Flip Rate={mad['flip_rate']:.3f}")
    lines.append("| Pinned Nodes | Pinning Density | lambda_1(L_bar_II) | Accuracy | Flip Rate |")
    lines.append("| :---: | :---: | :---: | :---: | :---: |")
    for row in results["exp3"]["pinning_sweep"]:
        lines.append(
            f"| {row['n_pinned']} | {row['pinning_density']:.3f} | {row['lambda_1_Lbar']:.4f} | "
            f"{row['accuracy']:.3f} | {row['flip_rate']:.3f} |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Grounded Belief Sheaves experiments.")
    parser.add_argument("--data-dir", type=Path, default=None, help="Directory containing exp1/exp2/exp3 datasets.")
    parser.add_argument("--out-dir", type=Path, default=Path("results"), help="Output directory for JSON/Markdown.")
    parser.add_argument("--n-exp1", type=int, default=60)
    parser.add_argument("--n-exp2", type=int, default=60)
    parser.add_argument("--n-exp3", type=int, default=100)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    openapi_zip: Optional[Path] = None
    contractnli_zip: Optional[Path] = None
    mmlu_pq: Optional[Path] = None

    if args.data_dir is not None:
        openapi_zip = args.data_dir / "exp1_openapi" / "openapi-directory-main.zip"
        if not openapi_zip.exists():
            openapi_zip = args.data_dir / "exp1_openapi_contracts" / "openapi-directory-main.zip"
        contractnli_zip = args.data_dir / "exp2_contractnli" / "contract-nli.zip"
        mmlu_pq = args.data_dir / "exp3_mmlu_pro" / "test-00000-of-00001.parquet"

    results = {
        "synthetic": run_synthetic_suite(seed=args.seed),
        "exp1": run_exp1(openapi_zip=openapi_zip, n_instances=args.n_exp1, seed=args.seed),
        "exp2": run_exp2(contractnli_zip=contractnli_zip, n_instances=args.n_exp2, seed=args.seed),
        "exp3": run_exp3(mmlu_parquet=mmlu_pq, n_questions=args.n_exp3, seed=args.seed),
    }

    args.out_dir.mkdir(parents=True, exist_ok=True)
    (args.out_dir / "results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    md = format_markdown_summary(results)
    (args.out_dir / "summary.md").write_text(md, encoding="utf-8")
    print(md)


if __name__ == "__main__":
    main()
