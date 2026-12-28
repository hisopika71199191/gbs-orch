# Verification & Lean 4 Formalization Report

**Target specification:** `lean_proofs/THEOREMS_SPEC.md`, `paper/sections/03_framework.tex`, `paper/sections/09_appendix.tex`  
**Toolchain:** Lean `v4.37.1` (`lean_proofs/lean-toolchain`) + Mathlib (`v4.37.1`)  
**Root aggregate:** `lean_proofs/LeanProofs.lean` (`lake build` exit code `0`, `18491` jobs, `0` errors, `0` `sorry`, `0` custom axioms)

---

## 1. Executive Summary

| Result | Natural-Language Status | Paper / Appendix Flaws & Corrections | Lean 4 Module(s) | Axiom Audit |
|---|---|---|---|---|
| **Lemma 1** (`lem:augmented-limits`, Appendix Lemma B.1) | **PROVED** (with 6 omitted proof steps closed and deterministic vs. statistical clauses separated) | Six proof omissions in Appendix B.1 (penalized-to-constrained convergence, closedness of $\operatorname{im}(\delta_I)$, attainment of $E_{\mathrm{rel}}$ when $\ker(\delta_I)\neq\{0\}$, $\omega$-dependent numerator for $x_I^*(\omega)$, Moore–Penrose SVD/KKT derivations, and cokernel-dimension vs. randomized $\chi^2$ separation). **No mathematical statement was false.** | `LeanProofs.Lemma1` (`Defs.lean`, `Part1.lean`, `Part2.lean`, `Part3.lean`) | `[propext, Classical.choice, Quot.sound]` |
| **Proposition 1** (`prop:detection`) | **PARTIALLY DISPROVED / REPAIRED & PROVED** | **Two genuine mathematical defects** in the paper + missing hypotheses:<br>1. `03_framework.tex` line 126 literally writes $T_{H^1}/\widetilde{q} \sim F_{\widetilde{q},\nu}$, omitting $/s^2$ (false for every finite $\nu$; e.g. at $\widetilde{q}=2,\nu=5$, $\operatorname{Var}(T_{H^1}/2)=1 \neq 125/9 = \operatorname{Var}(F_{2,5})$). Repaired to $(T_{H^1}/\widetilde{q})/s^2 \sim F_{\widetilde{q},\nu}$ (matching `09_appendix.tex` line 82).<br>2. Remark 1 / Appendix line 80 claims adding $(\sigma^2-1)\widetilde{q}$ slack to $D$ recovers Eq. (7)'s $\Omega(\sigma^2(\sqrt{\widetilde{q}\log\tfrac{1}{\alpha\beta}}+\log\tfrac{1}{\alpha\beta}))$ threshold for $\sigma > 1$; refuted (ratio diverges as $\widetilde{q}\to\infty$; yields linear-in-$\widetilde{q}$ threshold unless centered $\tau_\alpha^{\mathrm{HW}}$ or Gaussian baseline $b=\sigma^2\widetilde{q}$ is used).<br>3. Missing hypotheses: $\widetilde{q}=m_E \ge 1$, $\alpha,\beta\in(0,1)$ (and $\le 1/2$ for absolute constants), strict Hsu bound (`>` with $t>0$), $M_{\mathrm{conf}}\ge 1$, joint exchangeability, and $+\infty$ threshold when $\alpha < 1/(M_{\mathrm{conf}}+1)$. | `LeanProofs.Prop1` (`Projector.lean`, `Part1.lean`, `Part2.lean`, `Part3.lean`, `Examples.lean`) | `[propext, Classical.choice, Quot.sound]` |
| **Proposition 2** (`prop:sycophancy`) | **PARTIALLY DISPROVED / REPAIRED & PROVED** | **Three structural gaps/defects** in the literal statement & Appendix proof:<br>1. **Part 1 literal statement is false without adaptedness/joint independence:** if $s^{(t)}$ or $\gamma_t$ depends on current noise $\xi^{(t)}$, the cross term fails to vanish (explicit scalar counterexample $4 > 2$ at $\rho=0$ and two-agent counterexample $19\,012\,789/4\,826\,809 > 191/49$ at $t=3$). Repaired via $\mathcal{F}_t$-adapted $(x_I^{(t)},s^{(t)},\gamma_t)$ (Model A) or joint independence (Model B).<br>2. **Part 2 "persistent sycophancy along $\ker(L_{\mathcal{F}})$"** requires directional or accumulated persistence (pointwise norm-only alignment fails via alternating-sign counterexample), while Appendix's $c=0$ assumption is unnecessary ($v\in\ker(\bar{L}_{\mathcal{F}})\implies v^\top D_{\mathcal{F}}^{-1/2}\delta_I^\top\Sigma^{-1}c = 0$ for all $c$).<br>3. **Part 2 "with zero disagreement energy"** is false as a blanket claim for total $E_{\mathrm{edge}}^{(t)}$: kernel-aligned controls *add zero new disagreement*, while total $E_{\mathrm{edge}}^{(t)} = 0$ a.s. for all $t\ge 0$ holds if and only if $w^{(0)} = \delta_I x_I^{(0)} - c = 0$ a.s. and primal $\delta_I\xi^{(t)} = 0$ a.s. for all $t\ge 0$. | `LeanProofs.Prop2` (`Algebra.lean`, `Part1.lean`, `Part2.lean`, `Examples.lean`) | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 1** (`thm:glrt`) & **Remark 3** (`rem:leverage-blindspot`) | **PROVED INTACT** | All claims in Parts 1–3 and Remark 3 hold as stated (including rank-deficient/zero $S_{\tilde{e}}$, singular leave-one-out reduced Laplacian $\widetilde{L}_{II}^{(-\tilde{e})}$, observation specialization, GLRT identity, and leverage blind-spot identity). Only minor expository expansions were added in the audited manuscript. | `LeanProofs.Theorem1` (`Basic.lean`, `Core.lean`, `Examples.lean`) | `[propext, Classical.choice, Quot.sound]` |

---

## 2. Detailed Verification & Flaw Analysis

### 2.1 Lemma 1 (`lem:augmented-limits`, Appendix Lemma B.1)
- **Natural-language audited solution:** `.cogentic/problems/01-lemma1-augmented-limits/final-solution.md`
- **Status:** **PROVED** (every claim holds; Appendix B.1 proof had 6 omitted steps).
- **Appendix proof gaps identified & closed:**
  1. **Part 3 penalized-to-constrained convergence:** Appendix B.1 asserts convergence of the penalized quadratic minimum $T_{H^1}(\epsilon)$ to $\min_{\delta_I x_I = c}\|x_I - \hat{x}_I\|_{\Omega^{-1}}^2$ without proof. Closed via coercivity of $J_0(x) = \|x - \hat{x}_I\|_{\Omega^{-1}}^2$, compactness/cluster-point extraction for $\{x_\epsilon\}_{0<\epsilon\le 1}$, strict convexity on the feasible affine subspace $S_c = \{x : \delta_I x = c\}$, and squeeze bounds.
  2. **Infeasible branch ($\Delta_{\mathrm{infeas}} > 0$):** Appendix asserts $\min_{x_I}\|\delta_I x_I - c\|_{\Sigma_0^{-1}}^2 > 0$ when $c \notin \operatorname{im}(\delta_I)$ without proving attainment/closedness of $\operatorname{im}(\delta_I)$. Closed via orthogonal decomposition $\mathbb{R}^{n_I} = \ker(\delta_I) \oplus \ker(\delta_I)^\perp$ and Gram-matrix invertibility.
  3. **Attainment of $E_{\mathrm{rel}}$ when $\ker(\delta_I)\neq \{0\}$:** Closed explicitly (including empty dimensions $n_I = 0$ and $m_E = 0$).
  4. **Part 2 "degrees of freedom" remark:** Separated deterministic cokernel dimension $q = m_E - \operatorname{rank}(\delta_I) = \dim(\ker(\delta_I^\top))$ from the randomized Gaussian $\chi^2_q$ corollary.
  5. **Part 2 minimizer limit:** Included the $\omega$-dependent RHS $\delta_I^\top \Sigma^{-1} c + \omega^{-1}\Omega_0^{-1}\hat{x}_I$ in proving $x_I^*(\omega) \to L_{II}^{-1}\delta_I^\top \Sigma^{-1} c$ when $\ker(\delta_I) = \{0\}$.
  6. **Part 3 Moore–Penrose & $\chi^2$ derivations:** Proved $M^\dagger = M^\top (M M^\top)^\dagger$, $r^\top (\delta_I\Omega\delta_I^\top)^\dagger r$, $\operatorname{rank}(\delta_I\Omega\delta_I^\top) = \operatorname{rank}(\delta_I)$, and the randomized $\chi^2_{\operatorname{rank}(\delta_I)}$ corollary (with $\chi^2_0 = \delta_0$).
- **Lean 4 formalization (`LeanProofs.Lemma1`):**
  - `lemma1_part1`, `lemma1_part2_value_limit`, `lemma1_part2_minimizer_limit`, `lemma1_part2_cokernel_dim`, `lemma1_part3_infeasible`, `lemma1_part3_feasible`, `lemma1_part3_chi2_algebraic`.
  - Non-vacuity witnesses in `Lemma1.lean` (`NonVacuity` section) cover both a non-degenerate system (`m=2, n=1`) and a degenerate empty-internal-dimension infeasible system (`m=1, n=0`).
  - **Mathlib scope note:** Mathlib v4.37.1 has no built-in `chiSquared` measure API; `lemma1_part3_chi2_algebraic` formalizes the exact deterministic algebraic/covariance/rank core (`K = \delta_I \Omega \delta_I^\top`, `rank K = rank \delta_I`, `range K = range \delta_I`, KKT optimality, and quadratic form value).

---

### 2.2 Proposition 1 (`prop:detection`)
- **Natural-language audited solution:** `.cogentic/problems/02-prop1-detection/final-solution.md`
- **Status:** **TWO GENUINE ERRORS REFUTED & REPAIRED; ALL CORRECTED PARTS PROVED.**
- **Defects found in `paper/sections/03_framework.tex` and `paper/sections/09_appendix.tex`:**
  1. **False $F$-statistic formula (`03_framework.tex` line 126):** Literally asserts $T_{H^1}/\widetilde{q} \sim F_{\widetilde{q},\nu}$, omitting the random denominator $s^2$. Refuted for every finite $\nu$ (e.g., at $\widetilde{q}=2,\nu=5$, $\operatorname{Var}(T_{H^1}/2)=1 \neq 125/9 = \operatorname{Var}(F_{2,5})$ and $\mathbb{E}[T_{H^1}/2]=1 \neq 5/3 = \mathbb{E}[F_{2,5}]$). The Appendix formula $(T_{H^1}/\widetilde{q})/s^2 \sim F_{\widetilde{q},\nu}$ (with $\nu\in\mathbb{Z}_{>0}$, $s^2>0$ a.s., $\nu s^2 \sim \chi^2_\nu$ independent of the test draw, and $\widetilde{q}\ge 1$) is correct and proved.
  2. **Invalid $(\sigma^2 - 1)\widetilde{q}$ power-slack claim (`09_appendix.tex` line 80 / Remark 1):** Using the uncentered Hsu threshold $\tau_\alpha$ with $\sigma > 1$ in the unit-variance coordinate regime introduces a linear-in-$\widetilde{q}$ term $2(\sigma^2-1)\widetilde{q}$ whose ratio to $\sigma^2(\sqrt{\widetilde{q}\Lambda}+\Lambda)$ diverges as $\widetilde{q}\to\infty$; hence this route does **not** establish Eq. (7)'s $\Omega(\sigma^2(\sqrt{\widetilde{q}\log\tfrac{1}{\alpha\beta}}+\log\tfrac{1}{\alpha\beta}))$ scale uniformly in $\widetilde{q}$ (and a concrete unit-variance two-point distribution $\mathbb{P}(X=2)=1/5$, $\mathbb{P}(X=-1/2)=4/5$ forces $\sigma^2 \ge 25/16 > 1$). Only the Gaussian ($\sigma=1$, or matching baseline $\sigma^2\widetilde{q}$) and centered Hanson–Wright ($\tau_\alpha^{\mathrm{HW}}$) regimes achieve the $\sqrt{\widetilde{q}}$ scale.
  3. **Additional missing hypotheses & local proof gaps fixed:**
     - Requires $\widetilde{q} = m_E \ge 1$ (otherwise $\Pi_\perp = 0$, $\|\Pi_\perp\|_2 = 0 \neq 1$, $H_1$ is empty, $F_{0,\nu}$ is undefined).
     - Requires $\alpha,\beta \in (0,1)$ (and $\alpha,\beta \le 1/2$ to absorb $\log(2/(\alpha\beta))$ into a constant multiple of $\log(1/(\alpha\beta))$).
     - Hsu–Kakade–Zhang bound holds with **strict** `>` and $t > 0$ (non-strict `≥` fails at $A_0 = 0$).
     - Lower-tail limit in Hanson–Wright requires **decreasing** events $E_t = \{|Q_\perp - \widetilde{q}| > t\}$ and continuity from **above** as $t \uparrow D_{\mathrm{low}}$.
     - Split-conformal calibration requires $M_{\mathrm{conf}} \ge 1$, joint exchangeability of $(T_{H^1}, T_{H^1}^{(1)},\dots,T_{H^1}^{(M_{\mathrm{conf}})})$, tie-handling under strict rejection $T_{H^1} > \hat{\tau}_\alpha^{\mathrm{conf}}$, and $\hat{\tau}_\alpha^{\mathrm{conf}} = +\infty$ when $\alpha < 1/(M_{\mathrm{conf}}+1)$ (refuted without $+\infty$ via $M_{\mathrm{conf}}=1, \alpha=0.1$ giving Type-I error $1/2 > 0.1$).
- **Lean 4 formalization (`LeanProofs.Prop1`):**
  - `Projector.lean`: `WtW_eq_LII`, `LII_posDef`, `PiPerp_eq_I_sub`, `PiPerp_transpose`, `PiPerp_mul_self`, `trace_PiPerp`, `PiPerp_opNorm_eq_one`, `TH1_eq_normSq`, `TH1_expansion`.
  - `Part1.lean`: `exists_isometric_factor`, `TH1_eq_normSq_m_add_xi`, `integral_exp_mul_sq_gaussianReal`, `mgf_sum_sq_stdNormal`, `part1_noncentral_chi_square_mgf`.
  - `Part2.lean`: `VectorSubGaussianAt.integral_eq_zero`, `nonstrict_hkz_at_zero_matrix_fails`, `hkz_null_bound`, `power_reduction`, `measure_abs_ge_le_of_continuous_bound`, `gaussian_constant_8`/`12`, `gaussian_power_8`/`12`, `hw_threshold_bound_8`/`12`, `hw_power_8`/`12`, `slackRatio_unbounded`, `twoPoint_not_subGaussian_one`, `twoPoint_exists_admissible_sigma_gt_one`.
  - `Part3.lean`: `literal_F_claim_variance_refutation`, `literal_F_claim_mean_refutation`, `corrected_F_ratio_law`, `uniform_rank_of_marginal_symmetry`, `conformal_type_one_control`, `small_alpha_M1_top_convention`, `small_alpha_M1_naive_max_rejection_half`.
  - `Examples.lean`: non-zero `(m,n)=(1,1)` isometric projector witness and satisfiability witnesses.
  - **Mathlib scope notes:** Part 1 is proved via the exact noncentral chi-square MGF (`part1_noncentral_chi_square_mgf`); the generic HKZ/Rudelson–Vershynin inequalities and Laurent–Massart lower-tail bound are parameterized via explicit, faithful predicates (`HsuKakadeZhangBound`, `CenteredHansonWrightBound`, `hLow`); `corrected_F_ratio_law` defines `chiSqMeasure` via Mathlib's `gammaMeasure` and `fDistMeasure` via pushforward.

---

### 2.3 Proposition 2 (`prop:sycophancy`)
- **Natural-language audited solution:** `.cogentic/problems/03-prop2-sycophancy/final-solution.md`
- **Status:** **LITERAL STATEMENT REFUTED WITHOUT ADAPTEDNESS; REPAIRED & PROVED (PARTS 1 & 2).**
- **Defects found in `paper/sections/03_framework.tex` and `paper/sections/09_appendix.tex`:**
  1. **Part 1 missing adaptedness / joint-independence hypothesis:** Without assuming $(s^{(t)}, \gamma_t)$ are $\mathcal{F}_t$-measurable (Model A) or $\xi^{(t)}$ is independent of $(x_I^{(t)}, s^{(t)}, \gamma_t)$ (Model B), the cross term $\mathbb{E}[\langle M e^{(t)} + \eta \gamma_t \tilde{s}^{(t)}, \tilde{\xi}^{(t)}\rangle \mid \mathcal{F}_t]$ need not vanish. Explicitly refuted by both a scalar counterexample ($4 > 2$ at $t=1, \rho=0$) and a two-agent interior-spectrum counterexample ($19\,012\,789/4\,826\,809 > 191/49$ at $t=3, \rho=6/13$). Repaired and proved (including the separate $\rho=0$ branch and unscaled-jump variant).
  2. **Part 2 persistence formalization & $c=0$ assumption:** Pointwise kernel-projection norm alignment does not prevent cancellation (refuted by alternating-sign control $s^{(t)} = (-1)^t D_{\mathcal{F}}^{-1/2} v$). Repaired under both signed fixed-direction alignment ($\gamma_t \langle D_{\mathcal{F}}^{1/2} s^{(t)}, v\rangle \ge \gamma_0 \kappa$) and accumulated-projection alignment ($\|\sum_{j<t} \eta\gamma_j P_{\ker(\bar{L}_{\mathcal{F}})} D_{\mathcal{F}}^{1/2} s^{(j)}\|_2 \ge \kappa \eta \gamma_0 t$). Also showed Appendix's $c=0$ assumption is unnecessary because $\ker(\bar{L}_{\mathcal{F}}) \perp D_{\mathcal{F}}^{-1/2}\delta_I^\top\Sigma^{-1}c$ for all $c$.
  3. **Part 2 "with zero disagreement energy":** Separated "adds zero disagreement" ($w^{(t)} = w_\emptyset^{(t)}$ pathwise under $\delta_I s^{(t)} = 0$) from necessary-and-sufficient conditions for total zero disagreement ($E_{\mathrm{edge}}^{(t)} = 0$ a.s. $\forall t \iff \delta_I x_I^{(0)} - c = 0$ a.s. $\land$ primal $\delta_I \xi^{(t)} = 0$ a.s. $\forall t$).
- **Lean 4 formalization (`LeanProofs.Prop2`):**
  - `Algebra.lean`: `enorm_Mmat_le`, `rho_eq_zero_iff_Mmat_zero`, Rayleigh bounds, spectral decomposition helpers.
  - `Part1.lean`: `literal_counterexample_scalar`, `literal_counterexample_interior`, `pinned_contraction_whitened`, `pinned_contraction`, `pinned_contraction_whitened_unscaled`, `pinned_contraction_unscaled` (using Mathlib `Filtration` + `MeasureTheory.condExp` and `condExp_mul_of_stronglyMeasurable_left`).
  - `Part2.lean`: `kernel_equivalence`, `ker_Lbar_orthogonality`, `alternating_sign_counterexample`, `exists_kernel_projection`, `quadratic_drift_fixed_direction`, `quadratic_drift_accumulated_projection`, `disagreement_recursion`, `adds_zero_disagreement`, `total_zero_edge_iff`.
  - `Examples.lean`: non-vacuity witnesses `example_II_8_4_witness` ($c = 1 \neq 0$, exact drift $t^2$, zero disagreement) and `part1_positive_instance`.

---

### 2.4 Theorem 1 (`thm:glrt`) & Remark 3 (`rem:leverage-blindspot`)
- **Natural-language audited solution:** `.cogentic/problems/04-thm1-glrt/final-solution.md`
- **Status:** **PROVED INTACT** (zero flaws in statement or proof; expository expansions added for self-containment).
- **Verified results:**
  - Preliminary $S_{\tilde{e}} \succeq 0$, $\hat{h}_{\tilde{e}} \in \operatorname{im}(S_{\tilde{e}})$, and $S_{\tilde{e}} = 0 \implies \hat{h}_{\tilde{e}} = 0$.
  - Part 1: exact leave-one-out drop $\Delta E_{\tilde{e}} = \hat{h}_{\tilde{e}}^\top S_{\tilde{e}}^\dagger \hat{h}_{\tilde{e}}$ (attained even when the reduced Laplacian $\widetilde{L}_{II}^{(-\tilde{e})}$ is singular; reduces to $S_{\tilde{e}}^{-1}$ when $S_{\tilde{e}} \succ 0$ and $0$ when $S_{\tilde{e}} = 0$).
  - Part 2: agent specialization $S_{e_v} = \Omega_v - (\widetilde{L}_{II}^{-1})_{vv}$ and $\Delta E_{e_v} = (\hat{x}_v - x_v^*)^\top (\Omega_v - (\widetilde{L}_{II}^{-1})_{vv})^\dagger (\hat{x}_v - x_v^*)$.
  - Part 3: single-fault Gaussian GLRT identity $\Delta E_{\tilde{e}} = 2 \log \Lambda_{\tilde{e}}$.
  - Remark 3: noiseless leverage blind-spot identities $\|\hat{h}_{\tilde{e}}\|_{\widetilde{\Sigma}_{\tilde{e}}^{-1}}^2 = \tilde{\Delta}_{\tilde{e}}^\top (I - H_{\tilde{e}\tilde{e}})^2 \tilde{\Delta}_{\tilde{e}}$ and $\Delta E_{\tilde{e}} = \tilde{\Delta}_{\tilde{e}}^\top (I - H_{\tilde{e}\tilde{e}})\tilde{\Delta}_{\tilde{e}} = T_{H^1}$, plus null covariance $\operatorname{Cov}(\hat{h}_{\tilde{e}}) = S_{\tilde{e}}$ and rank identity $\operatorname{rank}(S_{\tilde{e}}) = \operatorname{rank}(E_{\tilde{e}}^\top \Pi_\perp E_{\tilde{e}})$.
- **Lean 4 formalization (`LeanProofs.Theorem1`):**
  - `Basic.lean`, `Core.lean`, `Theorem1.lean`, `Examples.lean`.
  - Main declarations: `preliminary_schur_posdef_range`, `part1_leave_one_out_drop`, `part2_observation_localization`, `part3_glrt_optimality`, `remark3_leverage_blind_spot`, `null_covariance_rank_identities`, plus concrete non-vacuity witness `Witness` in `Examples.lean`.
  - **Mathlib scope note:** Formalizes the exact deterministic profile-likelihood ratio identity, covariance matrix identity, and rank identity; the measure-level $\chi^2_{\operatorname{rank}(S_{\tilde{e}})}$ pushforward is documented as outside Mathlib v4.37.1's built-in distributions.

---

## 3. Build & Axiom Check Log

- **Full project build:** `cd lean_proofs && lake build` → exit code `0` (`18491` jobs, `0` errors).
- **Source scan across `lean_proofs/LeanProofs/`:** `0` occurrences of `sorry`, `admit`, `axiom `, `native_decide`, or `trustCompiler`.
- **`#print axioms` verification:** Checked across all 41 headline declarations in `LeanProofs.Lemma1`, `LeanProofs.Prop1`, `LeanProofs.Prop2`, and `LeanProofs.Theorem1`; every declaration depends exclusively on `[propext, Classical.choice, Quot.sound]`.
