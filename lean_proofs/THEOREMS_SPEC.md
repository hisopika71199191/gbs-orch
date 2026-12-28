# Formal Verification Task: Grounded Belief Sheaves

## Objective
Prove or disprove (and formalize in **Lean 4 with Mathlib**, zero `sorry`, zero custom `axiom`s) the four core mathematical results from *Grounded Belief Sheaves for Reliable Coordination of Heterogeneous LLM Agents*:

1. **Lemma 1 (Appendix Lemma B.1 — `lem:augmented-limits`):** Full-Rank Positivity, Obstruction Dimension, and Limiting Regimes ($\Omega \to \infty$ pure relative-sheaf limit and $\Sigma \to 0^+$ deterministic-edge limit).
2. **Proposition 1 (`prop:detection`):** Noise-Calibrated $H^1$ Obstruction Detection (Exact Gaussian null/alternative $\chi^2_{\widetilde{q}}$ distribution, sub-Gaussian tail bound & detection power, finite-sample $F$-adjustment & split-conformal Type-I control).
3. **Proposition 2 (`prop:sycophancy`):** Sycophancy-Resistant Stability via the Grounded Spectral Gap (Part 1: pinned contraction and bounded error floor when $\lambda_1(\bar{L}_{II}) > 0$; Part 2: unpinned unbounded drift $\Omega(t^2 \eta^2 \gamma_0^2)$ along $\ker(L_{\mathcal{F}})$ when $B = \emptyset$).
4. **Theorem 1 (`thm:glrt`):** Unified Exact Leave-One-Out Obstruction Drop and Single-Fault GLRT (Part 1: exact leave-one-out drop $\Delta E_{\tilde{e}} = \hat{h}_{\tilde{e}}^\top S_{\tilde{e}}^\dagger \hat{h}_{\tilde{e}}$ including rank-deficient Schur complement $S_{\tilde{e}} \succeq 0$; Part 2: agent specialization $S_{e_v} = \Omega_v - (\widetilde{L}_{II}^{-1})_{vv}$; Part 3: single-fault Gaussian GLRT identity $\Delta E_{\tilde{e}} = 2 \log \Lambda_{\tilde{e}}$; plus Remark 3 leverage blind-spot identity).

## Source Files & Candidate Proofs
- **Formal Statements & Notation:** `paper/sections/03_framework.tex` (Sections 3.2–3.3)
- **Candidate Natural-Language Proofs & Notation Table:** `paper/sections/09_appendix.tex` (Appendices A–B)

## Deliverables (written inside this repository)
1. **Lean 4 + Mathlib formalizations** inside `lean_proofs/LeanProofs/` (compiling cleanly via `cd lean_proofs && lake build` with `0` `sorry`s and standard Lean axioms only).
2. **Verification Summary Report** written to `lean_proofs/VERIFICATION_REPORT.md` documenting for each of Lemma 1, Proposition 1, Proposition 2, and Theorem 1:
   - Status (`PROVED` / `DISPROVED` / `PARTIAL` with exact scope),
   - Any flaws, missing hypotheses, or edge-case issues discovered in the Appendix candidate proofs,
   - Exact Lean file & declaration names, verified axiom check (`#print axioms`), and `lake build` result.
