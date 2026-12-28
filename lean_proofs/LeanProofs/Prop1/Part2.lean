import Mathlib
import LeanProofs.Prop1.Part1

/-! # Proposition 1, Part 2: sub-Gaussian tails, power reduction, and slack refutation

This file formalizes the measure-theoretic and scalar components of Part 2:

* the Hsu sub-Gaussian mgf condition and its zero-mean consequence;
* the strict Hsu–Kakade–Zhang quadratic-form tail condition and null control;
* the general power reduction lemma;
* the Gaussian and Hanson–Wright constants and decreasing-event continuity;
* the linear-in-`q` refutation of the uncentered `(σ²-1)q` slack route, including
  a concrete two-point witness.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.header false
set_option linter.style.longLine false

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Real Topology
open LeanProofs.Theorem1

namespace LeanProofs.Prop1

noncomputable section

variable {m n : ℕ}

/-! ### Sub-Gaussian mgf condition -/

lemma normSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ normSq v := by
  rw [normSq_eq_sum_sq]
  positivity

lemma normSq_smul {d : ℕ} (t : ℝ) (v : Fin d → ℝ) :
    normSq (t • v) = t ^ 2 * normSq v := by
  rw [normSq_eq_sum_sq, normSq_eq_sum_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- Componentwise scalar mgf sub-Gaussianity in every direction. -/
def VectorSubGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Fin (m + n) → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ v : Fin (m + n) → ℝ,
    HasSubgaussianMGF (fun ω => v ⬝ᵥ X ω)
      ⟨σ ^ 2 * normSq v, mul_nonneg (sq_nonneg σ) (normSq_nonneg v)⟩ P

/-- General dimension version of `VectorSubGaussian`. -/
def VectorSubGaussianAt {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : Ω → Fin d → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ v : Fin d → ℝ,
    HasSubgaussianMGF (fun ω => v ⬝ᵥ X ω)
      ⟨σ ^ 2 * normSq v, mul_nonneg (sq_nonneg σ) (normSq_nonneg v)⟩ P

lemma VectorSubGaussianAt.integrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : Ω → Fin d → ℝ} {σ : ℝ}
    (hX : VectorSubGaussianAt P X σ) (v : Fin d → ℝ) :
    Integrable (fun ω => v ⬝ᵥ X ω) P :=
  (hX.2 v).integrable

/-- Jensen upper bound on the mean of a scalar sub-Gaussian mgf variable. -/
lemma mean_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : NNReal}
    (hY : HasSubgaussianMGF Y c P) :
    ∫ ω, Y ω ∂P ≤ (c : ℝ) / 2 := by
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := convexOn_exp
  have hcont : ContinuousOn Real.exp (Set.univ : Set ℝ) := Real.continuous_exp.continuousOn
  have hclosed : IsClosed (Set.univ : Set ℝ) := isClosed_univ
  have hfs : ∀ᵐ ω ∂P, Y ω ∈ (Set.univ : Set ℝ) := by
    filter_upwards with ω; exact Set.mem_univ _
  have hgi : Integrable (Real.exp ∘ Y) P := by
    have h := hY.integrable_exp_mul 1
    simpa [Function.comp_def] using h
  have hj := hconv.map_integral_le hcont hclosed hfs hY.integrable hgi
  have hmg : ∫ ω, Real.exp (Y ω) ∂P ≤ Real.exp ((c : ℝ) * 1 ^ 2 / 2) := by
    simpa [mgf] using hY.mgf_le 1
  have hexp_le : Real.exp (∫ ω, Y ω ∂P) ≤ Real.exp ((c : ℝ) / 2) := by
    calc
      Real.exp (∫ ω, Y ω ∂P) ≤ ∫ ω, Real.exp (Y ω) ∂P := by
        simpa [Function.comp_def] using hj
      _ ≤ Real.exp ((c : ℝ) * 1 ^ 2 / 2) := hmg
      _ = Real.exp ((c : ℝ) / 2) := by ring_nf
  exact (Real.exp_le_exp.mp hexp_le)

/-- The mgf bound (P2-2.1) forces the vector to be zero mean. -/
theorem VectorSubGaussianAt.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin d → ℝ} {σ : ℝ}
    (hX : VectorSubGaussianAt P X σ) (v : Fin d → ℝ) :
    ∫ ω, v ⬝ᵥ X ω ∂P = 0 := by
  let a : ℝ := ∫ ω, v ⬝ᵥ X ω ∂P
  have hlin : ∀ t : ℝ, ∫ ω, (t • v) ⬝ᵥ X ω ∂P = t * a := by
    intro t
    have hpoint : ∀ ω, (t • v) ⬝ᵥ X ω = t * (v ⬝ᵥ X ω) := by
      intro ω
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
        mul_comm, mul_left_comm]
    calc
      ∫ ω, (t • v) ⬝ᵥ X ω ∂P = ∫ ω, t * (v ⬝ᵥ X ω) ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        exact hpoint ω
      _ = t * ∫ ω, v ⬝ᵥ X ω ∂P := integral_const_mul t _
      _ = t * a := rfl
  have hbound : ∀ t : ℝ,
      t * a ≤ σ ^ 2 * (t ^ 2 * normSq v) / 2 := by
    intro t
    have hdir := hX.2 (t • v)
    have hle := mean_le_of_hasSubgaussianMGF hdir
    have hcoef : ((⟨σ ^ 2 * normSq (t • v),
        mul_nonneg (sq_nonneg σ) (normSq_nonneg (t • v))⟩ : NNReal) : ℝ)
        = σ ^ 2 * (t ^ 2 * normSq v) := by
      simp [normSq_smul, mul_assoc]
    have hle' : ∫ ω, (t • v) ⬝ᵥ X ω ∂P
        ≤ σ ^ 2 * (t ^ 2 * normSq v) / 2 := by
      rw [← hcoef]
      exact hle
    rw [← hlin t]
    exact hle'
  by_contra hne
  have ha2pos : 0 < a ^ 2 := pow_two_pos_of_ne_zero hne
  let M : ℝ := σ ^ 2 * normSq v / 2
  have hM : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg (mul_nonneg (sq_nonneg σ) (normSq_nonneg v)) (by norm_num)
  let t : ℝ := a / (2 * (M + 1))
  have hdenpos : 0 < 2 * (M + 1) := by positivity
  have hta : t * a = a ^ 2 / (2 * (M + 1)) := by
    dsimp [t]
    field_simp [ne_of_gt hdenpos]
  have hMt2 : M * t ^ 2 = M * a ^ 2 / (4 * (M + 1) ^ 2) := by
    dsimp [t]
    field_simp [ne_of_gt hdenpos]
    ring
  have hineq := hbound t
  have hRHS : σ ^ 2 * (t ^ 2 * normSq v) / 2 = M * t ^ 2 := by
    dsimp [M]
    ring
  rw [hRHS, hta, hMt2] at hineq
  have hmul : 2 * (M + 1) * a ^ 2 ≤ M * a ^ 2 := by
    have hpos4 : 0 < 4 * (M + 1) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hineq (le_of_lt hpos4)
    -- simplify both sides
    have hleft : (4 * (M + 1) ^ 2) * (a ^ 2 / (2 * (M + 1)))
        = 2 * (M + 1) * a ^ 2 := by
      field_simp [ne_of_gt hdenpos]
      ring
    have hright : (4 * (M + 1) ^ 2) * (M * a ^ 2 / (4 * (M + 1) ^ 2))
        = M * a ^ 2 := by
      field_simp [ne_of_gt hpos4]
    rwa [hleft, hright] at h
  have hcontra : 2 * (M + 1) ≤ M := by
    exact le_of_mul_le_mul_right hmul ha2pos |>.trans_eq rfl |> fun h => by linarith
  linarith

lemma VectorSubGaussianAt.zero_mean {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin d → ℝ} {σ : ℝ}
    (hX : VectorSubGaussianAt P X σ) :
    ∀ i, ∫ ω, X ω i ∂P = 0 := by
  intro i
  have h := hX.integral_eq_zero (Pi.single i 1)
  have hpoint : ∀ ω, (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ X ω = X ω i := by
    intro ω
    simp [dotProduct, Pi.single_apply]
  calc
    ∫ ω, X ω i ∂P = ∫ ω, (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ X ω ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      exact (hpoint ω).symm
    _ = 0 := h

/-- Orthogonal projection preserves the sub-Gaussian mgf condition. -/
lemma VectorSubGaussianAt.transpose_mul {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin d → ℝ} {σ : ℝ}
    (hX : VectorSubGaussianAt P X σ) (U : Matrix (Fin d) (Fin q) ℝ)
    (hU : Uᵀ * U = 1) :
    VectorSubGaussianAt P (fun ω => Uᵀ *ᵥ X ω) σ := by
  refine ⟨hX.1, fun v => ?_⟩
  have hdir := hX.2 (U *ᵥ v)
  have hc : (⟨σ ^ 2 * normSq (U *ᵥ v),
      mul_nonneg (sq_nonneg σ) (normSq_nonneg (U *ᵥ v))⟩ : NNReal)
      = ⟨σ ^ 2 * normSq v, mul_nonneg (sq_nonneg σ) (normSq_nonneg v)⟩ := by
    ext
    simp [normSq_mulVec_of_orthonormal_cols U hU v]
  rw [hc] at hdir
  refine hdir.congr (ae_of_all P fun ω => ?_)
  change (U *ᵥ v) ⬝ᵥ X ω = v ⬝ᵥ (Uᵀ *ᵥ X ω)
  calc
    (U *ᵥ v) ⬝ᵥ X ω = X ω ⬝ᵥ (U *ᵥ v) := dotProduct_comm _ _
    _ = (Uᵀ *ᵥ X ω) ⬝ᵥ v := by
      have h := dotProduct_mulVec_transpose_rect Uᵀ (X ω) v
      simpa using h.symm
    _ = v ⬝ᵥ (Uᵀ *ᵥ X ω) := dotProduct_comm _ _

/-! ### Strict Hsu–Kakade–Zhang quadratic-form condition -/

/-- The strict Hsu–Kakade–Zhang quadratic-form tail inequality for all `A ⪰ 0`, `t > 0`. -/
def HsuKakadeZhangBound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : Ω → Fin d → ℝ) (σ : ℝ) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℝ, A.PosSemidef → ∀ t : ℝ, 0 < t →
    P.real {ω | (X ω) ⬝ᵥ (A *ᵥ X ω) >
      σ ^ 2 * (Matrix.trace A + 2 * Real.sqrt (Matrix.trace (A * A) * t) +
        2 * ‖A‖ * t)} ≤ Real.exp (-t)

/-- The strict inequality in `HsuKakadeZhangBound` is necessary at `A = 0`:
the non-strict version `P(... ≥ ...)` would require `1 ≤ exp(-t)`. -/
lemma nonstrict_hkz_at_zero_matrix_fails
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ) (ht : 0 < t) :
    ¬ (P.real {_ω : Ω | (0 : ℝ) ≥ 0 ^ 2 *
        (Matrix.trace (0 : Matrix (Fin 1) (Fin 1) ℝ) +
          2 * Real.sqrt (Matrix.trace ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0) * t) +
          2 * ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ * t)} ≤ Real.exp (-t)) := by
  have hset : {_ω : Ω | (0 : ℝ) ≥ 0 ^ 2 *
      (Matrix.trace (0 : Matrix (Fin 1) (Fin 1) ℝ) +
        2 * Real.sqrt (Matrix.trace ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0) * t) +
        2 * ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖ * t)} = Set.univ := by
    ext ω
    simp
  rw [hset]
  have huniv : P.real (Set.univ : Set Ω) = 1 := by simp
  rw [huniv]
  have hlt : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

/-- Nonnegativity of a quadratic form with positive semidefinite matrix. -/
lemma quadForm_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have h := hA.dotProduct_mulVec_nonneg x
  simpa using h

/-- The strict HKZ inequality applied to the identity matrix gives the Euclidean norm bound. -/
lemma HsuKakadeZhangBound.identity {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : Ω → Fin d → ℝ} {σ : ℝ}
    (hHKZ : HsuKakadeZhangBound P X σ) (hd : 1 ≤ d) :
    ∀ t : ℝ, 0 < t →
      P.real {ω | normSq (X ω) > σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t)}
        ≤ Real.exp (-t) := by
  intro t ht
  have hI : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have h := hHKZ 1 hI t ht
  have htrace : Matrix.trace (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  have htrace2 : Matrix.trace ((1 : Matrix (Fin d) (Fin d) ℝ) * 1) = (d : ℝ) := by
    rw [Matrix.one_mul, htrace]
  have hnorm : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
    have hproj : IsStarProjection (1 : Matrix (Fin d) (Fin d) ℝ) := IsStarProjection.one _
    have hne : (1 : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := by
      intro h0
      have htr := htrace
      rw [h0, Matrix.trace_zero] at htr
      have : (0 : ℝ) < d := by exact_mod_cast hd
      linarith
    exact (IsStarProjection.norm_eq_one_iff hproj).mpr hne
  have hquad : ∀ ω : Ω, (X ω) ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ X ω)
      = normSq (X ω) := by
    intro ω
    rw [Matrix.one_mulVec]
    rfl
  have heq : {ω : Ω | (X ω) ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ X ω) >
      σ ^ 2 * (Matrix.trace (1 : Matrix (Fin d) (Fin d) ℝ) +
        2 * Real.sqrt (Matrix.trace ((1 : Matrix (Fin d) (Fin d) ℝ) * 1) * t) +
        2 * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ * t)}
      = {ω : Ω | normSq (X ω) > σ ^ 2 * (d + 2 * Real.sqrt (d * t) + 2 * t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hquad ω, htrace, htrace2, hnorm]
    ring_nf
  rw [heq] at h
  exact h

/-- Null calibration threshold (P2-2.3). -/
def hkzThreshold (d : ℕ) (σ α : ℝ) : ℝ :=
  σ ^ 2 * (d + 2 * Real.sqrt (d * Real.log (1 / α)) + 2 * Real.log (1 / α))

/-- Under the strict HKZ condition, the identity-matrix quadratic form has Type-I error `≤ α`. -/
theorem hkz_null_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : Ω → Fin d → ℝ} {σ : ℝ}
    (hHKZ : HsuKakadeZhangBound P X σ) (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | normSq (X ω) > hkzThreshold d σ α} ≤ α := by
  have hlog : 0 < Real.log (1 / α) := by
    apply Real.log_pos
    exact (one_lt_div hα0).mpr hα1
  have h := hHKZ.identity hd (Real.log (1 / α)) hlog
  have hexp : Real.exp (-Real.log (1 / α)) = α := by
    have hpos : 0 < 1 / α := by positivity
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp [ne_of_gt hα0]
  rw [← hexp] at h ⊢
  simpa [hkzThreshold] using h

/-! ### Power reduction lemma -/

/-! ### Measurability helpers -/

lemma measurable_dotProduct_of_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {v : Fin d → ℝ} {X : Ω → Fin d → ℝ}
    (hX : ∀ i, Measurable fun ω => X ω i) :
    Measurable fun ω => v ⬝ᵥ X ω := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ (fun i _ => measurable_const.mul (hX i))

lemma measurable_normSq_of_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → Fin d → ℝ} (hX : ∀ i, Measurable fun ω => X ω i) :
    Measurable fun ω => normSq (X ω) := by
  simp only [normSq_eq_sum_sq]
  exact Finset.measurable_sum Finset.univ (fun i _ => (hX i).pow_const 2)

lemma normSq_add {d : ℕ} (u v : Fin d → ℝ) :
    normSq (u + v) = normSq u + 2 * (u ⬝ᵥ v) + normSq v := by
  unfold normSq
  calc
    (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ (u + v) + v ⬝ᵥ (u + v) := add_dotProduct u v (u + v)
    _ = (u ⬝ᵥ u + u ⬝ᵥ v) + (v ⬝ᵥ u + v ⬝ᵥ v) := by
      rw [dotProduct_add, dotProduct_add]
    _ = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      rw [dotProduct_comm v u]
      ring

/-- General power reduction (Section 7.2). -/
theorem power_reduction
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (μ : Fin d → ℝ) (η : Ω → Fin d → ℝ) (σ a D b Dlow τ β x : ℝ)
    (hσ : 0 < σ) (hη : VectorSubGaussianAt P η σ)
    (hmeas : ∀ i, Measurable fun ω => η ω i)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : x = Real.sqrt (normSq μ))
    (hxpos : 0 < x)
    (ha : a = σ * Real.sqrt (2 * Real.log (2 / β)))
    (hD : τ = D + b - Dlow)
    (hx2 : normSq μ > 2 * D + 4 * a ^ 2)
    (hQ : P.real {ω | normSq (η ω) ≤ b - Dlow} ≤ β / 2) :
    P.real {ω | normSq (μ + η ω) > τ} ≥ 1 - β := by
  have hlogpos : 0 < Real.log (2 / β) := by
    apply Real.log_pos
    rw [one_lt_div hβ0]
    linarith
  have hapos : 0 < a := by
    rw [ha]
    positivity
  let Y : Ω → ℝ := fun ω => 2 * (μ ⬝ᵥ η ω)
  let cY : NNReal := ⟨σ ^ 2 * normSq (2 • μ),
    mul_nonneg (sq_nonneg σ) (normSq_nonneg (2 • μ))⟩
  have hYsub : HasSubgaussianMGF Y cY P := by
    have hdir := hη.2 (2 • μ)
    refine hdir.congr (ae_of_all P fun ω => ?_)
    change (2 • μ) ⬝ᵥ η ω = 2 * (μ ⬝ᵥ η ω)
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hYneg : HasSubgaussianMGF (fun ω => -Y ω) cY P := hYsub.neg
  have hcY : (cY : ℝ) = 4 * σ ^ 2 * normSq μ := by
    have h1 : (cY : ℝ) = σ ^ 2 * normSq (2 • μ) := by
      dsimp [cY]
      exact NNReal.coe_mk _ _
    have hns : normSq (2 • μ) = 4 * normSq μ := by
      rw [normSq_eq_sum_sq, normSq_eq_sum_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hns]
    ring
  have hYtail : P.real {ω | Y ω ≤ -2 * a * x} ≤ β / 2 := by
    have heps : 0 ≤ 2 * a * x := by positivity
    have hcg := hYneg.measure_ge_le (X := fun ω => -Y ω) (c := cY) heps
    have hset : {ω | 2 * a * x ≤ -Y ω} = {ω | Y ω ≤ -2 * a * x} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hset] at hcg
    refine le_trans hcg ?_
    have hexp : (2 * a * x) ^ 2 / (2 * (cY : ℝ)) = Real.log (2 / β) := by
      rw [hcY]
      have hxa : x ^ 2 = normSq μ := by
        rw [hx, Real.sq_sqrt (normSq_nonneg μ)]
      have ha2eq : a ^ 2 = 2 * σ ^ 2 * Real.log (2 / β) := by
        rw [ha]
        have hlogpos' : 0 ≤ 2 * Real.log (2 / β) := by linarith
        rw [mul_pow, Real.sq_sqrt hlogpos']
        ring
      have hnum : (2 * a * x) ^ 2 = 4 * a ^ 2 * x ^ 2 := by ring
      rw [hnum, hxa, ha2eq]
      have hnsq_pos : normSq μ ≠ 0 := by
        have : 0 < normSq μ := by rw [← hxa]; positivity
        exact ne_of_gt this
      have hsig_pos : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ)
      field_simp [hsig_pos, hnsq_pos]
    have hexp' : Real.exp (-(2 * a * x) ^ 2 / (2 * (cY : ℝ))) = β / 2 := by
      have harg : -(2 * a * x) ^ 2 / (2 * (cY : ℝ)) = -Real.log (2 / β) := by
        rw [← hexp]
        ring
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [ne_of_gt hβ0]
    rw [hexp']
  let A : Set Ω := {ω | Y ω > -2 * a * x}
  let B : Set Ω := {ω | normSq (η ω) > b - Dlow}
  have hAcompl : P.real Aᶜ ≤ β / 2 := by
    have hsub : Aᶜ = {ω | Y ω ≤ -2 * a * x} := by
      ext ω
      change ¬ (Y ω > -2 * a * x) ↔ Y ω ≤ -2 * a * x
      constructor <;> intro h <;> linarith
    rw [hsub]
    exact hYtail
  have hBcompl : P.real Bᶜ ≤ β / 2 := by
    have hsub : Bᶜ = {ω | normSq (η ω) ≤ b - Dlow} := by
      ext ω
      change ¬ (normSq (η ω) > b - Dlow) ↔ normSq (η ω) ≤ b - Dlow
      constructor <;> intro h <;> linarith
    rw [hsub]
    exact hQ
  have hYmeas : Measurable Y := by
    have h := measurable_dotProduct_of_measurable (v := μ) hmeas
    exact measurable_const.mul h
  have hQmeas : Measurable (fun ω => normSq (η ω)) :=
    measurable_normSq_of_measurable hmeas
  have hAm : NullMeasurableSet A P := by
    have h : MeasurableSet A := by
      have : A = {ω | -2 * a * x < Y ω} := by
        ext ω
        change (Y ω > -2 * a * x) ↔ -2 * a * x < Y ω
        exact Iff.rfl
      rw [this]
      exact measurableSet_lt measurable_const hYmeas
    exact h.nullMeasurableSet
  have hBm : NullMeasurableSet B P := by
    have h : MeasurableSet B := by
      have : B = {ω | b - Dlow < normSq (η ω)} := by
        ext ω
        change (normSq (η ω) > b - Dlow) ↔ b - Dlow < normSq (η ω)
        exact Iff.rfl
      rw [this]
      exact measurableSet_lt measurable_const hQmeas
    exact h.nullMeasurableSet
  have hABmeas : NullMeasurableSet (A ∩ B) P := hAm.inter hBm
  have hcompl_union : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
    ext ω; simp
  have hcompl_le : P.real (A ∩ B)ᶜ ≤ β := by
    rw [hcompl_union]
    calc
      P.real (Aᶜ ∪ Bᶜ) ≤ P.real Aᶜ + P.real Bᶜ := measureReal_union_le _ _
      _ ≤ β / 2 + β / 2 := add_le_add hAcompl hBcompl
      _ = β := by ring
  have hAB_lower : P.real (A ∩ B) ≥ 1 - β := by
    have hc := measureReal_compl₀ (μ := P) hABmeas
    have huniv : P.real (Set.univ : Set Ω) = 1 := by simp
    linarith
  have hsubset : A ∩ B ⊆ {ω | normSq (μ + η ω) > τ} := by
    intro ω hω
    obtain ⟨hAω, hBω⟩ := hω
    have hT : normSq (μ + η ω) = normSq μ + Y ω + normSq (η ω) := by
      rw [show Y ω = 2 * (μ ⬝ᵥ η ω) from rfl]
      exact normSq_add μ (η ω)
    simp only [Set.mem_ofPred_eq]
    rw [hT]
    have hxa : x ^ 2 = normSq μ := by
      rw [hx, Real.sq_sqrt (normSq_nonneg μ)]
    have hquad : 2 * a * x ≤ x ^ 2 / 2 + 2 * a ^ 2 := by
      nlinarith [sq_nonneg (x - 2 * a)]
    have hDineq : x ^ 2 - 2 * a * x - D > 0 := by
      have hx2' : x ^ 2 > 2 * D + 4 * a ^ 2 := by rwa [hxa]
      linarith
    have hYgt : Y ω > -2 * a * x := hAω
    have hQgt : normSq (η ω) > b - Dlow := hBω
    have hx2eq : normSq μ = x ^ 2 := hxa.symm
    linarith
  have hmono : P.real (A ∩ B) ≤ P.real {ω | normSq (μ + η ω) > τ} :=
    measureReal_mono hsubset
  linarith


/-! ### Decreasing events and continuity from above -/

/-- Continuity from above along `t ↑ D`: if `P(|Q - q| > t) ≤ g(t)` for all `t > 0`
and `g` is continuous, then `P(|Q - q| ≥ D) ≤ g(D)` for `D > 0`. -/
lemma measure_abs_ge_le_of_continuous_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ : Measurable Q) {q D : ℝ} (hD : 0 < D)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ t : ℝ, 0 < t → P.real {ω | |Q ω - q| > t} ≤ g t) :
    P.real {ω | |Q ω - q| ≥ D} ≤ g D := by
  let t : ℕ → ℝ := fun n => D * (1 - 1 / ((n : ℝ) + 2))
  let s : ℕ → Set Ω := fun n => {ω | |Q ω - q| > t n}
  have htpos : ∀ n : ℕ, 0 < t n := by
    intro n
    dsimp [t]
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hinv : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hpos : 0 < 1 - 1 / ((n : ℝ) + 2) := by linarith
    exact mul_pos hD hpos
  have htlt : ∀ n : ℕ, t n < D := by
    intro n
    dsimp [t]
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hinv : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hden
    have hinv_lt_one : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hden]
      linarith
    have hpos : 0 < 1 - 1 / ((n : ℝ) + 2) := by linarith
    nlinarith
  have htmono : Monotone t := by
    intro a b hab
    dsimp [t]
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hden_le : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
      have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
      linarith
    have hinv : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact hden_le
    have hsub : 1 - 1 / ((a : ℝ) + 2) ≤ 1 - 1 / ((b : ℝ) + 2) := by linarith
    exact mul_le_mul_of_nonneg_left hsub (le_of_lt hD)
  have hstep : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcomp := h0.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr' ?_
    filter_upwards with n
    dsimp [Function.comp_apply]
    congr 1
    push_cast
    ring
  have htend : Tendsto t atTop (𝓝 D) := by
    have hsub : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hstep
    have hmul := tendsto_const_nhds.mul (a := D) hsub
    simpa [t] using hmul
  have hs_anti : Antitone s := by
    intro a b hab ω hω
    dsimp [s] at hω ⊢
    exact lt_of_le_of_lt (htmono hab) hω
  have hs_meas : ∀ n, NullMeasurableSet (s n) P := by
    intro n
    have hmeasAbs : Measurable (fun ω => |Q ω - q|) := by
      have h1 : Measurable (fun ω => Q ω - q) := hQ.sub_const q
      exact h1.abs
    have hset : s n = {ω | |Q ω - q| > t n} := rfl
    rw [hset]
    exact (measurableSet_lt measurable_const hmeasAbs).nullMeasurableSet
  have hInter : (⋂ n, s n) = {ω | |Q ω - q| ≥ D} := by
    ext ω
    constructor
    · intro hmem
      simp only [Set.mem_ofPred_eq]
      by_contra h
      have hlt : |Q ω - q| < D := by linarith
      have hev : ∀ᶠ n : ℕ in atTop, |Q ω - q| < t n :=
        htend.eventually (isOpen_Ioi.mem_nhds hlt)
      obtain ⟨n, hn⟩ := hev.exists
      have hsn : ω ∈ s n := Set.mem_iInter.mp hmem n
      dsimp [s] at hsn
      linarith
    · intro hge
      rw [Set.mem_iInter]
      intro n
      dsimp [s]
      simp only [Set.mem_ofPred_eq] at hge ⊢
      have hlt := htlt n
      linarith
  have hμtend : Tendsto (P ∘ s) atTop (𝓝 (P (⋂ n, s n))) :=
    tendsto_measure_iInter_atTop (μ := P) (s := s) hs_meas hs_anti
      ⟨0, measure_ne_top P (s 0)⟩
  have hlim_ne : P (⋂ n, s n) ≠ ⊤ := measure_ne_top P _
  have hreal : Tendsto (fun n => P.real (s n)) atTop (𝓝 (P.real (⋂ n, s n))) := by
    have h := (ENNReal.tendsto_toReal hlim_ne).comp hμtend
    simpa [Measure.real_def, Function.comp_def] using h
  have hgtend : Tendsto (fun n => g (t n)) atTop (𝓝 (g D)) :=
    hg.continuousAt.tendsto.comp htend
  have hle_eventually : ∀ᶠ n : ℕ in atTop, P.real (s n) ≤ g (t n) :=
    Filter.Eventually.of_forall fun n => hbound (t n) (htpos n)
  have hle := le_of_tendsto_of_tendsto hreal hgtend hle_eventually
  rw [hInter] at hle
  exact hle


/-! ### Gaussian constants algebra (Section 7.3) -/

/-- `log(1/x)`. -/
def logInv (x : ℝ) : ℝ := Real.log (1 / x)

/-- `Λ = log(1/α) + log(1/β)`. -/
def gaussLambda (α β : ℝ) : ℝ := logInv α + logInv β

/-- `x₀ = log(2/β)`. -/
def gaussX0 (β : ℝ) : ℝ := Real.log (2 / β)

/-- `Λ₂ = log(1/α) + log(2/β)`. -/
def gaussLambda2 (α β : ℝ) : ℝ := logInv α + gaussX0 β

/-- `D = τ - b + D_low = 2√(q l_α) + 2 l_α + 2√(q x₀)`. -/
def gaussD (q α β : ℝ) : ℝ :=
  2 * Real.sqrt (q * logInv α) + 2 * logInv α + 2 * Real.sqrt (q * gaussX0 β)

/-- `a = √(2 log(2/β))`. -/
def gaussA (β : ℝ) : ℝ := Real.sqrt (2 * gaussX0 β)

/-- `τ_α = q + 2√(q l_α) + 2 l_α`. -/
def gaussTau (q α : ℝ) : ℝ :=
  q + 2 * Real.sqrt (q * logInv α) + 2 * logInv α

lemma sqrt_add_sqrt_le_two_sqrt_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt u + Real.sqrt v ≤ 2 * Real.sqrt (u + v) := by
  have hA : 0 ≤ Real.sqrt u + Real.sqrt v := by positivity
  have hsq : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 4 * (u + v) := by
    have h2uv : 2 * Real.sqrt u * Real.sqrt v ≤ u + v := by
      nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v),
        Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith
  have hle : Real.sqrt u + Real.sqrt v ≤ Real.sqrt (4 * (u + v)) := by
    rw [Real.le_sqrt hA (by positivity)]
    exact hsq
  have h4 : Real.sqrt (4 * (u + v)) = 2 * Real.sqrt (u + v) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rwa [h4] at hle

lemma logInv_nonneg_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ logInv x := by
  unfold logInv
  apply Real.log_nonneg
  rw [one_le_div hx0]
  linarith

lemma gaussX0_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < gaussX0 β := by
  unfold gaussX0
  apply Real.log_pos
  exact (one_lt_div hβ0).mpr (by linarith)

lemma gaussA_sq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (gaussA β) ^ 2 = 2 * gaussX0 β := by
  unfold gaussA
  rw [Real.sq_sqrt]
  have := gaussX0_pos hβ0 hβ1
  nlinarith

lemma gaussD_expr {q α β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    2 * gaussD q α β + 4 * (gaussA β) ^ 2
      = 4 * Real.sqrt (q * logInv α) + 4 * Real.sqrt (q * gaussX0 β)
        + 4 * logInv α + 8 * gaussX0 β := by
  unfold gaussD
  rw [gaussA_sq hβ0 hβ1]
  ring

/-- The `8` constant of (P2-4.6). -/
lemma gaussian_constant_8 {q α β : ℝ} (hq : 0 ≤ q)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    2 * gaussD q α β + 4 * (gaussA β) ^ 2
      ≤ 8 * (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β) := by
  set lα := logInv α
  set x0 := gaussX0 β
  have hlα : 0 ≤ lα := logInv_nonneg_of_lt_one hα0 hα1
  have hx0 : 0 ≤ x0 := le_of_lt (gaussX0_pos hβ0 hβ1)
  have hΛ2 : gaussLambda2 α β = lα + x0 := rfl
  rw [gaussD_expr hβ0 (by linarith)]
  have hsqrt : Real.sqrt (q * lα) + Real.sqrt (q * x0)
      ≤ 2 * Real.sqrt (q * lα + q * x0) := by
    apply sqrt_add_sqrt_le_two_sqrt_add
    · positivity
    · positivity
  have hqadd : q * lα + q * x0 = q * (lα + x0) := by ring
  rw [hqadd] at hsqrt
  have hsqrt4 : 4 * Real.sqrt (q * lα) + 4 * Real.sqrt (q * x0)
      ≤ 8 * Real.sqrt (q * (lα + x0)) := by
    nlinarith
  have hlin : 4 * lα + 8 * x0 ≤ 8 * (lα + x0) := by linarith
  rw [hΛ2]
  nlinarith

/-- The `12` constant of (P2-4.7). -/
lemma gaussian_constant_12 {q α β : ℝ} (hq : 0 ≤ q)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    2 * gaussD q α β + 4 * (gaussA β) ^ 2
      ≤ 12 * (Real.sqrt (q * gaussLambda α β) + gaussLambda α β) := by
  have hupper : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → Real.log 2 ≤ logInv x := by
    intro x hx0 hx1
    unfold logInv
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hx0]
    linarith
  have hlα_ge : Real.log 2 ≤ logInv α := hupper α hα0 hα1
  have hlβ_ge : Real.log 2 ≤ logInv β := hupper β hβ0 hβ1
  have hlα_nonneg : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 (by linarith)
  have hlβ_nonneg : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 (by linarith)
  have hx0_eq : gaussX0 β = Real.log 2 + logInv β := by
    unfold gaussX0 logInv
    rw [show 2 / β = 2 * (1 / β) by field_simp]
    rw [Real.log_mul (by norm_num) (by positivity)]
  have hx0_le_Λ : gaussX0 β ≤ gaussLambda α β := by
    unfold gaussLambda
    rw [hx0_eq]
    linarith
  have hlα_le_Λ : logInv α ≤ gaussLambda α β := by
    unfold gaussLambda
    linarith
  have hΛnonneg : 0 ≤ gaussLambda α β := by
    unfold gaussLambda
    linarith
  have hqΛ : 0 ≤ q * gaussLambda α β := mul_nonneg hq hΛnonneg
  rw [gaussD_expr hβ0 (by linarith)]
  have hsqrt_lα : Real.sqrt (q * logInv α) ≤ Real.sqrt (q * gaussLambda α β) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hlα_le_Λ hq
  have hsqrt_x0 : Real.sqrt (q * gaussX0 β) ≤ Real.sqrt (q * gaussLambda α β) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hx0_le_Λ hq
  have hsqrt_sum : 4 * Real.sqrt (q * logInv α) + 4 * Real.sqrt (q * gaussX0 β)
      ≤ 8 * Real.sqrt (q * gaussLambda α β) := by linarith
  have hlin : 4 * logInv α + 8 * gaussX0 β ≤ 12 * gaussLambda α β := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q * gaussLambda α β) := Real.sqrt_nonneg _
  nlinarith

/-- Gaussian-regime power reduction using the `8` constant. -/
theorem gaussian_power_8
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (μ : Fin d → ℝ) (η : Ω → Fin d → ℝ)
    (hη : VectorSubGaussianAt P η 1)
    (hmeas : ∀ i, Measurable fun ω => η ω i)
    {q α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 ≤ q)
    (hLow : P.real {ω | normSq (η ω) ≤ q - 2 * Real.sqrt (q * gaussX0 β)} ≤ β / 2)
    (hμ : normSq μ > 8 * (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β)) :
    P.real {ω | normSq (μ + η ω) > gaussTau q α} ≥ 1 - β := by
  have hlα_pos : 0 < logInv α := by
    unfold logInv
    apply Real.log_pos
    exact (one_lt_div hα0).mpr hα1
  have hx0_pos : 0 < gaussX0 β := gaussX0_pos hβ0 hβ1
  have hΛ2_nonneg : 0 ≤ gaussLambda2 α β := by
    unfold gaussLambda2
    exact add_nonneg (le_of_lt hlα_pos) (le_of_lt hx0_pos)
  have hμpos : 0 < normSq μ := by
    have hscale_nonneg : 0 ≤ 8 * (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β) := by
      have : 0 ≤ q * gaussLambda2 α β := mul_nonneg hq hΛ2_nonneg
      positivity
    linarith
  have hxpos : 0 < Real.sqrt (normSq μ) := Real.sqrt_pos.mpr hμpos
  have hx2 : normSq μ > 2 * gaussD q α β + 4 * (gaussA β) ^ 2 :=
    lt_of_le_of_lt (gaussian_constant_8 hq hα0 hα1 hβ0 hβ1) hμ
  have ha : gaussA β = 1 * Real.sqrt (2 * Real.log (2 / β)) := by
    unfold gaussA gaussX0
    ring_nf
  have hD : gaussTau q α = gaussD q α β + q - 2 * Real.sqrt (q * gaussX0 β) := by
    unfold gaussTau gaussD
    ring
  have hres := power_reduction μ η 1 (gaussA β) (gaussD q α β) q
    (2 * Real.sqrt (q * gaussX0 β)) (gaussTau q α) β (Real.sqrt (normSq μ))
    (by norm_num) hη hmeas hβ0 hβ1 rfl hxpos ha hD hx2 (by simpa using hLow)
  simpa using hres

/-- Gaussian-regime power reduction using the `12` constant for `α, β ≤ 1/2`. -/
theorem gaussian_power_12
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (μ : Fin d → ℝ) (η : Ω → Fin d → ℝ)
    (hη : VectorSubGaussianAt P η 1)
    (hmeas : ∀ i, Measurable fun ω => η ω i)
    {q α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hq : 0 ≤ q)
    (hLow : P.real {ω | normSq (η ω) ≤ q - 2 * Real.sqrt (q * gaussX0 β)} ≤ β / 2)
    (hμ : normSq μ > 12 * (Real.sqrt (q * gaussLambda α β) + gaussLambda α β)) :
    P.real {ω | normSq (μ + η ω) > gaussTau q α} ≥ 1 - β := by
  have hα1' : α < 1 := by linarith
  have hβ1' : β < 1 := by linarith
  have hx2 : normSq μ > 2 * gaussD q α β + 4 * (gaussA β) ^ 2 :=
    lt_of_le_of_lt (gaussian_constant_12 hq hα0 hα1 hβ0 hβ1) hμ
  have hΛ_nonneg : 0 ≤ gaussLambda α β := by
    unfold gaussLambda
    exact add_nonneg (logInv_nonneg_of_lt_one hα0 hα1')
      (logInv_nonneg_of_lt_one hβ0 hβ1')
  have hμpos : 0 < normSq μ := by
    have hscale_nonneg : 0 ≤ 12 * (Real.sqrt (q * gaussLambda α β) + gaussLambda α β) := by
      have : 0 ≤ q * gaussLambda α β := mul_nonneg hq hΛ_nonneg
      positivity
    linarith
  have hxpos : 0 < Real.sqrt (normSq μ) := Real.sqrt_pos.mpr hμpos
  have ha : gaussA β = 1 * Real.sqrt (2 * Real.log (2 / β)) := by
    unfold gaussA gaussX0
    ring_nf
  have hD : gaussTau q α = gaussD q α β + q - 2 * Real.sqrt (q * gaussX0 β) := by
    unfold gaussTau gaussD
    ring
  have hres := power_reduction μ η 1 (gaussA β) (gaussD q α β) q
    (2 * Real.sqrt (q * gaussX0 β)) (gaussTau q α) β (Real.sqrt (normSq μ))
    (by norm_num) hη hmeas hβ0 hβ1' rfl hxpos ha hD hx2 (by simpa using hLow)
  simpa using hres

/-- Null control in the identity-covariance Gaussian regime via the HKZ hypothesis. -/
theorem gaussian_null_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → Fin d → ℝ} (hHKZ : HsuKakadeZhangBound P X 1) (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | normSq (X ω) > gaussTau (d : ℝ) α} ≤ α := by
  have h := hkz_null_bound (P := P) hHKZ hd hα0 hα1
  have heq : hkzThreshold d 1 α = gaussTau (d : ℝ) α := by
    unfold hkzThreshold gaussTau logInv
    norm_num
  rwa [heq] at h


/-! ### Centered Hanson–Wright bound and constants (Section 7.4) -/

/-- The centered Hanson–Wright quadratic-form tail inequality (P2-5.3) with explicit
constants `K` and `c`. -/
def CenteredHansonWrightBound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : Ω → Fin d → ℝ) (K c : ℝ) : Prop :=
  0 < K ∧ 0 < c ∧ ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsHermitian → ∀ t : ℝ, 0 < t →
    P.real {ω | |(X ω) ⬝ᵥ (A *ᵥ X ω) -
        ∫ ω', (X ω') ⬝ᵥ (A *ᵥ X ω') ∂P| > t}
      ≤ 2 * Real.exp (-c * min
          (t ^ 2 / (K ^ 4 * Matrix.trace (A * A)))
          (t / (K ^ 2 * ‖A‖)))

/-- The calibrated deviation `t_w` of (P2-5.6). -/
def hwD (K c q w : ℝ) : ℝ :=
  K ^ 2 * (Real.sqrt (q * w / c) + w / c)

/-- The Hanson–Wright lower-tail envelope `g(t)`. -/
def hwG (K c q t : ℝ) : ℝ :=
  2 * Real.exp (-c * min (t ^ 2 / (K ^ 4 * q)) (t / (K ^ 2)))

/-- The HW threshold `τ_α^{HW} = q + D_up`. -/
def hwTau (K c q α : ℝ) : ℝ := q + hwD K c q (Real.log (2 / α))

/-- The HW power constant `C_*^{(2)}`. -/
def hwC2 (c : ℝ) : ℝ := max (32 * Real.sqrt (2 / c)) (64 / c + 8)

/-- The HW power constant `C_*`. -/
def hwC (c : ℝ) : ℝ := max (32 * Real.sqrt (2 / c)) (40 / c + 8)

lemma continuous_hwG (K c q : ℝ) : Continuous (fun t : ℝ => hwG K c q t) := by
  unfold hwG
  continuity

lemma hwD_pos {K c q w : ℝ} (hK : 0 < K) (hc : 0 < c) (hq : 0 < q) (hw : 0 < w) :
    0 < hwD K c q w := by
  unfold hwD
  have hqw : 0 < q * w / c := by positivity
  have hsqrt : 0 < Real.sqrt (q * w / c) := Real.sqrt_pos.mpr hqw
  have hwdiv : 0 < w / c := by positivity
  nlinarith [sq_pos_of_pos hK]

lemma hwD_div_K2 {K c q w : ℝ} (hK : 0 < K) :
    hwD K c q w / K ^ 2 = Real.sqrt (q * w / c) + w / c := by
  unfold hwD
  field_simp [ne_of_gt hK]

lemma hwD_left_arg_ge {K c q w : ℝ} (hK : 0 < K) (hc : 0 < c) (hq : 0 < q)
    (hw : 0 < w) :
    w / c ≤ (hwD K c q w) ^ 2 / (K ^ 4 * q) := by
  have hqwc : 0 ≤ q * w / c := le_of_lt (by positivity)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q * w / c) := Real.sqrt_nonneg _
  have hwdiv_nonneg : 0 ≤ w / c := le_of_lt (by positivity)
  have hsq : q * w / c ≤ (Real.sqrt (q * w / c) + w / c) ^ 2 := by
    have hs := Real.sq_sqrt hqwc
    nlinarith [sq_nonneg (w / c)]
  have hqne : q ≠ 0 := ne_of_gt hq
  have hKne : K ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hK)
  have hK4ne : K ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hK)
  have hcalc : (hwD K c q w) ^ 2 / (K ^ 4 * q)
      = (Real.sqrt (q * w / c) + w / c) ^ 2 / q := by
    unfold hwD
    field_simp [hKne, hK4ne, hqne]
  rw [hcalc, le_div_iff₀ hq]
  have : w / c * q = q * w / c := by field_simp [ne_of_gt hc]
  rw [this]
  exact hsq

lemma hwD_right_arg_ge {K c q w : ℝ} (hK : 0 < K) (hc : 0 < c) (hw : 0 < w) :
    w / c ≤ hwD K c q w / K ^ 2 := by
  rw [hwD_div_K2 hK]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q * w / c) := Real.sqrt_nonneg _
  linarith

lemma hwG_hwD_le {K c q w : ℝ} (hK : 0 < K) (hc : 0 < c) (hq : 0 < q)
    (hw : 0 < w) :
    hwG K c q (hwD K c q w) ≤ 2 * Real.exp (-w) := by
  unfold hwG
  have h1 := hwD_left_arg_ge hK hc hq hw
  have h2 := hwD_right_arg_ge (q := q) hK hc hw
  have hmin : w / c ≤ min ((hwD K c q w) ^ 2 / (K ^ 4 * q))
      (hwD K c q w / K ^ 2) := le_min h1 h2
  have hcmin : w ≤ c * min ((hwD K c q w) ^ 2 / (K ^ 4 * q))
      (hwD K c q w / K ^ 2) := by
    have := mul_le_mul_of_nonneg_left hmin (le_of_lt hc)
    field_simp [ne_of_gt hc] at this
    linarith
  have hexp : Real.exp (-c * min ((hwD K c q w) ^ 2 / (K ^ 4 * q))
      (hwD K c q w / K ^ 2)) ≤ Real.exp (-w) := by
    apply Real.exp_le_exp.mpr
    linarith
  nlinarith

lemma hw_lower_tail_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQmeas : Measurable Q) {q K c β : ℝ}
    (hq : 0 < q) (hK : 0 < K) (hc : 0 < c)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hTail : ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | |Q ω - q| > t} ≤ hwG K c q t) :
    P.real {ω : Ω | Q ω ≤ q - hwD K c q (Real.log (4 / β))} ≤ β / 2 := by
  have hlog : 0 < Real.log (4 / β) := by
    apply Real.log_pos
    exact (one_lt_div hβ0).mpr (by linarith)
  have hDpos : 0 < hwD K c q (Real.log (4 / β)) := hwD_pos hK hc hq hlog
  have hge := measure_abs_ge_le_of_continuous_bound (P := P) hQmeas
    (q := q) (D := hwD K c q (Real.log (4 / β))) hDpos
    (continuous_hwG K c q) hTail
  have hbound : hwG K c q (hwD K c q (Real.log (4 / β))) ≤ β / 2 := by
    have h := hwG_hwD_le hK hc hq hlog
    refine le_trans h ?_
    have hexp : Real.exp (-Real.log (4 / β)) = β / 4 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [ne_of_gt hβ0]
    rw [hexp]
    ring_nf
    nlinarith
  have hsubset : {ω : Ω | Q ω ≤ q - hwD K c q (Real.log (4 / β))}
      ⊆ {ω : Ω | |Q ω - q| ≥ hwD K c q (Real.log (4 / β))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hDle : 0 ≤ hwD K c q (Real.log (4 / β)) := le_of_lt hDpos
    have hnonpos : Q ω - q ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  have hmono : P.real {ω : Ω | Q ω ≤ q - hwD K c q (Real.log (4 / β))}
      ≤ P.real {ω : Ω | |Q ω - q| ≥ hwD K c q (Real.log (4 / β))} :=
    measureReal_mono hsubset (measure_ne_top P _)
  exact le_trans hmono (le_trans hge hbound)

lemma hw_upper_tail_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQmeas : Measurable Q) {q K c α : ℝ}
    (hq : 0 < q) (hK : 0 < K) (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hTail : ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | |Q ω - q| > t} ≤ hwG K c q t) :
    P.real {ω : Ω | Q ω > q + hwD K c q (Real.log (2 / α))} ≤ α := by
  have hlog : 0 < Real.log (2 / α) := by
    apply Real.log_pos
    rw [one_lt_div hα0]
    linarith
  have hDpos : 0 < hwD K c q (Real.log (2 / α)) := hwD_pos hK hc hq hlog
  have hsubset : {ω : Ω | Q ω > q + hwD K c q (Real.log (2 / α))}
      ⊆ {ω : Ω | |Q ω - q| > hwD K c q (Real.log (2 / α))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hpos : 0 < Q ω - q := by linarith
    rw [abs_of_pos hpos]
    linarith
  have hmono : P.real {ω : Ω | Q ω > q + hwD K c q (Real.log (2 / α))}
      ≤ P.real {ω : Ω | |Q ω - q| > hwD K c q (Real.log (2 / α))} :=
    measureReal_mono hsubset (measure_ne_top P _)
  have htail := hTail (hwD K c q (Real.log (2 / α))) hDpos
  have hbound : hwG K c q (hwD K c q (Real.log (2 / α))) ≤ α := by
    have h := hwG_hwD_le hK hc hq hlog
    refine le_trans h ?_
    have hexp : Real.exp (-Real.log (2 / α)) = α / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [ne_of_gt hα0]
    rw [hexp]
    linarith
  exact le_trans hmono (le_trans htail hbound)


/-! ### HW constant algebra (Section 7.4.5) -/

/-- The effective sub-Gaussian amplitude `a = σ √(2 log(2/β))`. -/
def hwA (σ β : ℝ) : ℝ := σ * Real.sqrt (2 * gaussX0 β)

lemma log2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

lemma log4_eq_two_log2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

lemma gaussU_eq_log2_add_logInv {x : ℝ} (hx : 0 < x) :
    Real.log (2 / x) = Real.log 2 + logInv x := by
  unfold logInv
  rw [show 2 / x = 2 * (1 / x) by field_simp [ne_of_gt hx]]
  rw [Real.log_mul (by norm_num) (by positivity)]

lemma logInv_four_div {β : ℝ} (hβ0 : 0 < β) :
    Real.log (4 / β) = 2 * Real.log 2 + logInv β := by
  unfold logInv
  rw [show 4 / β = (4 : ℝ) * (1 / β) by field_simp [ne_of_gt hβ0]]
  rw [Real.log_mul (by norm_num) (by positivity), log4_eq_two_log2]

lemma hw_sα_le_two_Lambda2 {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.log (2 / α) ≤ 2 * gaussLambda2 α β := by
  have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1
  have hlβ : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 hβ1
  have hpos2 : 0 < Real.log (2 : ℝ) := log2_pos
  rw [gaussU_eq_log2_add_logInv hα0]
  unfold gaussLambda2 gaussX0
  rw [gaussU_eq_log2_add_logInv hβ0]
  linarith

lemma hw_sβ_le_two_Lambda2 {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.log (4 / β) ≤ 2 * gaussLambda2 α β := by
  have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1
  have hlβ : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 hβ1
  rw [logInv_four_div hβ0]
  unfold gaussLambda2 gaussX0
  rw [gaussU_eq_log2_add_logInv hβ0]
  linarith

lemma hw_log2_beta_le_Lambda2 {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    gaussX0 β ≤ gaussLambda2 α β := by
  have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1
  unfold gaussLambda2
  linarith

lemma hw_sα_le_two_Lambda {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    Real.log (2 / α) ≤ 2 * gaussLambda α β := by
  have hα1' : α < 1 := by linarith
  have hβ1' : β < 1 := by linarith
  have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1'
  have hlβ : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 hβ1'
  have hβge : Real.log 2 ≤ logInv β := by
    unfold logInv
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hβ0]
    linarith
  rw [gaussU_eq_log2_add_logInv hα0]
  unfold gaussLambda
  linarith

lemma hw_sβ_le_two_Lambda {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    Real.log (4 / β) ≤ 2 * gaussLambda α β := by
  have hα1' : α < 1 := by linarith
  have hβ1' : β < 1 := by linarith
  have hlβ : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 hβ1'
  have hαge : Real.log 2 ≤ logInv α := by
    unfold logInv
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hα0]
    linarith
  rw [logInv_four_div hβ0]
  unfold gaussLambda
  linarith

lemma hw_log2_beta_le_Lambda {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    gaussX0 β ≤ gaussLambda α β := by
  have hβ1' : β < 1 := by linarith
  have hαge : Real.log 2 ≤ logInv α := by
    unfold logInv
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hα0]
    linarith
  rw [gaussX0, gaussU_eq_log2_add_logInv hβ0]
  unfold gaussLambda
  linarith

/-- The `8`-threshold algebra of (P2-5.13)–(P2-5.14). -/
lemma hw_threshold_bound_8 {σ K c q α β : ℝ}
    (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hq : 0 < q)
    (hK2 : K ^ 2 ≤ 8 * σ ^ 2)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    2 * (hwD K c q (Real.log (2 / α)) + hwD K c q (Real.log (4 / β)))
      + 4 * (hwA σ β) ^ 2
      ≤ hwC2 c * σ ^ 2 *
          (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β) := by
  set sα := Real.log (2 / α)
  set sβ := Real.log (4 / β)
  set Λ2 := gaussLambda2 α β
  set x0 := gaussX0 β
  have hsα_pos : 0 < sα := by
    dsimp [sα]; apply Real.log_pos; rw [one_lt_div hα0]; linarith
  have hsβ_pos : 0 < sβ := by
    dsimp [sβ]; apply Real.log_pos; rw [one_lt_div hβ0]; linarith
  have hx0_pos : 0 < x0 := gaussX0_pos hβ0 hβ1
  have hΛ2_pos : 0 < Λ2 := by
    dsimp [Λ2, gaussLambda2]
    have : 0 < logInv α := by
      unfold logInv; apply Real.log_pos; rw [one_lt_div hα0]; exact hα1
    linarith
  have hΛ2_nonneg : 0 ≤ Λ2 := le_of_lt hΛ2_pos
  have hsα_le : sα ≤ 2 * Λ2 := by
    dsimp [sα, Λ2]; exact hw_sα_le_two_Lambda2 hα0 hα1 hβ0 hβ1
  have hsβ_le : sβ ≤ 2 * Λ2 := by
    dsimp [sβ, Λ2]; exact hw_sβ_le_two_Lambda2 hα0 hα1 hβ0 hβ1
  have hx0_le : x0 ≤ Λ2 := by
    dsimp [x0, Λ2]; exact hw_log2_beta_le_Lambda2 hα0 hα1
  have hqΛ2_nonneg : 0 ≤ q * Λ2 := mul_nonneg (le_of_lt hq) hΛ2_nonneg
  have hsqrtα : Real.sqrt (q * sα / c) ≤ Real.sqrt (2 * q * Λ2 / c) := by
    apply Real.sqrt_le_sqrt
    have hle : q * sα ≤ q * (2 * Λ2) := mul_le_mul_of_nonneg_left hsα_le (le_of_lt hq)
    rw [div_le_div_iff₀ hc hc] at *
    nlinarith
  have hsqrtβ : Real.sqrt (q * sβ / c) ≤ Real.sqrt (2 * q * Λ2 / c) := by
    apply Real.sqrt_le_sqrt
    have hle : q * sβ ≤ q * (2 * Λ2) := mul_le_mul_of_nonneg_left hsβ_le (le_of_lt hq)
    rw [div_le_div_iff₀ hc hc] at *
    nlinarith
  have hsum_le : sα + sβ ≤ 4 * Λ2 := by linarith
  have hD_eq : hwD K c q sα + hwD K c q sβ
      = K ^ 2 * (Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c)
          + (sα + sβ) / c) := by
    unfold hwD
    ring
  have hbracket_nonneg : 0 ≤ Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c)
      + (sα + sβ) / c := by
    have h1 : 0 ≤ Real.sqrt (q * sα / c) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (q * sβ / c) := Real.sqrt_nonneg _
    have h3 : 0 ≤ (sα + sβ) / c := by positivity
    linarith
  have hK2_nonneg : 0 ≤ K ^ 2 := sq_nonneg K
  have hbracket_le :
      Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c) + (sα + sβ) / c
        ≤ 2 * Real.sqrt (2 * q * Λ2 / c) + 4 * Λ2 / c := by
    have hdiv : (sα + sβ) / c ≤ 4 * Λ2 / c := by
      apply div_le_div_of_nonneg_right hsum_le (le_of_lt hc)
    linarith
  have hD_le : hwD K c q sα + hwD K c q sβ
      ≤ 8 * σ ^ 2 * (2 * Real.sqrt (2 * q * Λ2 / c) + 4 * Λ2 / c) := by
    rw [hD_eq]
    calc
      K ^ 2 * (Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c) + (sα + sβ) / c)
          ≤ K ^ 2 * (2 * Real.sqrt (2 * q * Λ2 / c) + 4 * Λ2 / c) :=
            mul_le_mul_of_nonneg_left hbracket_le hK2_nonneg
      _ ≤ 8 * σ ^ 2 * (2 * Real.sqrt (2 * q * Λ2 / c) + 4 * Λ2 / c) :=
            mul_le_mul_of_nonneg_right hK2 (by positivity)
  have hsqrt_factor : Real.sqrt (2 * q * Λ2 / c)
      = Real.sqrt (2 / c) * Real.sqrt (q * Λ2) := by
    rw [← Real.sqrt_mul]
    · congr 1
      field_simp
    · positivity
  have hA_sq : (hwA σ β) ^ 2 = 2 * σ ^ 2 * x0 := by
    unfold hwA
    rw [mul_pow, Real.sq_sqrt]
    · ring
    · have := gaussX0_pos hβ0 (by linarith : β < 1); linarith
  -- assemble
  have h2D : 2 * (hwD K c q sα + hwD K c q sβ)
      ≤ 32 * σ ^ 2 * Real.sqrt (2 / c) * Real.sqrt (q * Λ2)
        + 64 * σ ^ 2 * (Λ2 / c) := by
    have := mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsqrt_factor] at this
    ring_nf at this ⊢
    linarith
  have h4a : 4 * (hwA σ β) ^ 2 = 8 * σ ^ 2 * x0 := by rw [hA_sq]; ring
  have h4a_le : 4 * (hwA σ β) ^ 2 ≤ 8 * σ ^ 2 * Λ2 := by
    rw [h4a]
    have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith [mul_le_mul_of_nonneg_left hx0_le hσ2]
  have hC2_A : 32 * Real.sqrt (2 / c) ≤ hwC2 c := le_max_left _ _
  have hC2_B : 64 / c + 8 ≤ hwC2 c := le_max_right _ _
  have hC2_nonneg : 0 ≤ hwC2 c := le_trans (by positivity) hC2_A
  have hroot_nonneg : 0 ≤ Real.sqrt (q * Λ2) := Real.sqrt_nonneg _
  have hinner : 32 * Real.sqrt (2 / c) * Real.sqrt (q * Λ2) + (64 / c + 8) * Λ2
      ≤ hwC2 c * (Real.sqrt (q * Λ2) + Λ2) := by
    have h1 := mul_le_mul_of_nonneg_right hC2_A hroot_nonneg
    have h2 := mul_le_mul_of_nonneg_right hC2_B hΛ2_nonneg
    nlinarith
  have hσ2_nonneg : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hinner2 := mul_le_mul_of_nonneg_left hinner hσ2_nonneg
  have hfinal : 2 * (hwD K c q sα + hwD K c q sβ) + 4 * (hwA σ β) ^ 2
      ≤ σ ^ 2 * (32 * Real.sqrt (2 / c) * Real.sqrt (q * Λ2)
        + (64 / c + 8) * Λ2) := by
    ring_nf at h2D h4a_le ⊢
    linarith
  refine le_trans hfinal ?_
  have htarget : σ ^ 2 * (32 * Real.sqrt (2 / c) * Real.sqrt (q * Λ2)
        + (64 / c + 8) * Λ2)
      ≤ σ ^ 2 * (hwC2 c * (Real.sqrt (q * Λ2) + Λ2)) :=
    mul_le_mul_of_nonneg_left hinner hσ2_nonneg
  refine le_trans htarget ?_
  exact le_of_eq (by ring)

/-- The `12`-threshold algebra of (P2-5.15). -/
lemma hw_threshold_bound_12 {σ K c q α β : ℝ}
    (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hq : 0 < q)
    (hK2 : K ^ 2 ≤ 8 * σ ^ 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    2 * (hwD K c q (Real.log (2 / α)) + hwD K c q (Real.log (4 / β)))
      + 4 * (hwA σ β) ^ 2
      ≤ hwC c * σ ^ 2 *
          (Real.sqrt (q * gaussLambda α β) + gaussLambda α β) := by
  have hα1' : α < 1 := by linarith
  have hβ1' : β < 1 := by linarith
  set sα := Real.log (2 / α)
  set sβ := Real.log (4 / β)
  set Λ := gaussLambda α β
  set x0 := gaussX0 β
  have hsα_pos : 0 < sα := by
    dsimp [sα]; apply Real.log_pos; rw [one_lt_div hα0]; linarith
  have hsβ_pos : 0 < sβ := by
    dsimp [sβ]; apply Real.log_pos; rw [one_lt_div hβ0]; linarith
  have hx0_pos : 0 < x0 := gaussX0_pos hβ0 (by linarith)
  have hlα_ge : Real.log 2 ≤ logInv α := by
    unfold logInv; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hα0]; linarith
  have hlβ_ge : Real.log 2 ≤ logInv β := by
    unfold logInv; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hβ0]; linarith
  have hΛ_ge : 2 * Real.log 2 ≤ Λ := by
    dsimp [Λ, gaussLambda]
    linarith
  have hΛ_pos : 0 < Λ := by
    have hpos2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hΛ_nonneg : 0 ≤ Λ := le_of_lt hΛ_pos
  have hsα_le : sα ≤ 2 * Λ := by
    dsimp [sα, Λ]; exact hw_sα_le_two_Lambda hα0 hα1 hβ0 hβ1
  have hsβ_le : sβ ≤ 2 * Λ := by
    dsimp [sβ, Λ]; exact hw_sβ_le_two_Lambda hα0 hα1 hβ0 hβ1
  have hsum_le : sα + sβ ≤ (5 / 2 : ℝ) * Λ := by
    have hlogsum : sα + sβ = Λ + 3 * Real.log 2 := by
      dsimp [sα, sβ, Λ, gaussLambda, logInv]
      rw [show 2 / α = 2 * (1 / α) by field_simp]
      rw [show 4 / β = 4 * (1 / β) by field_simp]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [h4]
      ring
    rw [hlogsum]
    nlinarith
  have hx0_le : x0 ≤ Λ := by
    dsimp [x0, Λ]; exact hw_log2_beta_le_Lambda hα0 hα1 hβ0 hβ1
  have hqΛ_nonneg : 0 ≤ q * Λ := mul_nonneg (le_of_lt hq) hΛ_nonneg
  have hsqrtα : Real.sqrt (q * sα / c) ≤ Real.sqrt (2 * q * Λ / c) := by
    apply Real.sqrt_le_sqrt
    have hle : q * sα ≤ q * (2 * Λ) := mul_le_mul_of_nonneg_left hsα_le (le_of_lt hq)
    rw [div_le_div_iff₀ hc hc] at *
    nlinarith
  have hsqrtβ : Real.sqrt (q * sβ / c) ≤ Real.sqrt (2 * q * Λ / c) := by
    apply Real.sqrt_le_sqrt
    have hle : q * sβ ≤ q * (2 * Λ) := mul_le_mul_of_nonneg_left hsβ_le (le_of_lt hq)
    rw [div_le_div_iff₀ hc hc] at *
    nlinarith
  have hD_eq : hwD K c q sα + hwD K c q sβ
      = K ^ 2 * (Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c)
          + (sα + sβ) / c) := by
    unfold hwD
    ring
  have hK2_nonneg : 0 ≤ K ^ 2 := sq_nonneg K
  have hbracket_le :
      Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c) + (sα + sβ) / c
        ≤ 2 * Real.sqrt (2 * q * Λ / c) + (5 / 2 : ℝ) * Λ / c := by
    have hdiv : (sα + sβ) / c ≤ ((5 / 2 : ℝ) * Λ) / c :=
      div_le_div_of_nonneg_right hsum_le (le_of_lt hc)
    linarith
  have hbracket_nonneg : 0 ≤ Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c)
      + (sα + sβ) / c := by
    have h1 : 0 ≤ Real.sqrt (q * sα / c) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (q * sβ / c) := Real.sqrt_nonneg _
    have h3 : 0 ≤ (sα + sβ) / c := by positivity
    linarith
  have hD_le : hwD K c q sα + hwD K c q sβ
      ≤ 8 * σ ^ 2 * (2 * Real.sqrt (2 * q * Λ / c) + (5 / 2 : ℝ) * Λ / c) := by
    rw [hD_eq]
    calc
      K ^ 2 * (Real.sqrt (q * sα / c) + Real.sqrt (q * sβ / c) + (sα + sβ) / c)
          ≤ K ^ 2 * (2 * Real.sqrt (2 * q * Λ / c) + (5 / 2 : ℝ) * Λ / c) :=
            mul_le_mul_of_nonneg_left hbracket_le hK2_nonneg
      _ ≤ 8 * σ ^ 2 * (2 * Real.sqrt (2 * q * Λ / c) + (5 / 2 : ℝ) * Λ / c) :=
            mul_le_mul_of_nonneg_right hK2 (by positivity)
  have hsqrt_factor : Real.sqrt (2 * q * Λ / c)
      = Real.sqrt (2 / c) * Real.sqrt (q * Λ) := by
    rw [← Real.sqrt_mul]
    · congr 1
      field_simp
    · positivity
  have hA_sq : (hwA σ β) ^ 2 = 2 * σ ^ 2 * x0 := by
    unfold hwA
    rw [mul_pow, Real.sq_sqrt]
    · ring
    · have := gaussX0_pos hβ0 (by linarith : β < 1); linarith
  have h2D : 2 * (hwD K c q sα + hwD K c q sβ)
      ≤ 32 * σ ^ 2 * Real.sqrt (2 / c) * Real.sqrt (q * Λ)
        + 40 * σ ^ 2 * (Λ / c) := by
    have := mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsqrt_factor] at this
    ring_nf at this ⊢
    linarith
  have h4a : 4 * (hwA σ β) ^ 2 = 8 * σ ^ 2 * x0 := by rw [hA_sq]; ring
  have h4a_le : 4 * (hwA σ β) ^ 2 ≤ 8 * σ ^ 2 * Λ := by
    rw [h4a]
    have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith [mul_le_mul_of_nonneg_left hx0_le hσ2]
  have hC_A : 32 * Real.sqrt (2 / c) ≤ hwC c := le_max_left _ _
  have hC_B : 40 / c + 8 ≤ hwC c := le_max_right _ _
  have hroot_nonneg : 0 ≤ Real.sqrt (q * Λ) := Real.sqrt_nonneg _
  have hinner : 32 * Real.sqrt (2 / c) * Real.sqrt (q * Λ) + (40 / c + 8) * Λ
      ≤ hwC c * (Real.sqrt (q * Λ) + Λ) := by
    have h1 := mul_le_mul_of_nonneg_right hC_A hroot_nonneg
    have h2 := mul_le_mul_of_nonneg_right hC_B hΛ_nonneg
    nlinarith
  have hσ2_nonneg : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hfinal : 2 * (hwD K c q sα + hwD K c q sβ) + 4 * (hwA σ β) ^ 2
      ≤ σ ^ 2 * (32 * Real.sqrt (2 / c) * Real.sqrt (q * Λ)
        + (40 / c + 8) * Λ) := by
    ring_nf at h2D h4a_le ⊢
    linarith
  refine le_trans hfinal ?_
  have htarget : σ ^ 2 * (32 * Real.sqrt (2 / c) * Real.sqrt (q * Λ)
        + (40 / c + 8) * Λ)
      ≤ σ ^ 2 * (hwC c * (Real.sqrt (q * Λ) + Λ)) :=
    mul_le_mul_of_nonneg_left hinner hσ2_nonneg
  refine le_trans htarget ?_
  exact le_of_eq (by ring)


lemma measurable_mulVec_of_measurable {Ω : Type*} [MeasurableSpace Ω] {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℝ) {X : Ω → Fin c → ℝ}
    (hX : ∀ i, Measurable fun ω => X ω i) :
    ∀ j, Measurable fun ω => (A *ᵥ X ω) j := by
  intro j
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ (fun i _ => measurable_const.mul (hX i))

lemma normSq_mulVec_eq_dotProduct {d : ℕ} {Proj : Matrix (Fin d) (Fin d) ℝ}
    (hsym : Projᵀ = Proj) (hidem : Proj * Proj = Proj) (v : Fin d → ℝ) :
    normSq (Proj *ᵥ v) = v ⬝ᵥ (Proj *ᵥ v) := by
  unfold normSq
  calc
    (Proj *ᵥ v) ⬝ᵥ (Proj *ᵥ v) = v ⬝ᵥ (Projᵀ *ᵥ (Proj *ᵥ v)) :=
      dotProduct_mulVec_transpose Proj v (Proj *ᵥ v)
    _ = v ⬝ᵥ ((Projᵀ * Proj) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ (Proj *ᵥ v) := by rw [hsym, hidem]

lemma hw_tail_of_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → Fin d → ℝ} {K c : ℝ}
    (hHW : CenteredHansonWrightBound P X K c)
    (Proj : Matrix (Fin d) (Fin d) ℝ) (hProjherm : Proj.IsHermitian)
    {q : ℝ} (hmean : ∫ ω, (X ω) ⬝ᵥ (Proj *ᵥ X ω) ∂P = q)
    (htrace : Matrix.trace (Proj * Proj) = q) (hnorm : ‖Proj‖ = 1) :
    ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | |(X ω) ⬝ᵥ (Proj *ᵥ X ω) - q| > t} ≤ hwG K c q t := by
  intro t ht
  have h := hHW.2.2 Proj hProjherm t ht
  simpa [hwG, hmean, htrace, hnorm] using h

/-- Power reduction in the centered Hanson–Wright coordinate branch with the
constant `C_*^{(2)}`. -/
theorem hw_power_8
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d qdim : ℕ} (X : Ω → Fin d → ℝ) (U : Matrix (Fin d) (Fin qdim) ℝ)
    (Proj : Matrix (Fin d) (Fin d) ℝ) (μ : Fin qdim → ℝ)
    {σ K c q α β : ℝ}
    (hσ : 0 < σ) (hc : 0 < c) (hq : 0 < q)
    (hXsub : VectorSubGaussianAt P X σ)
    (hmeasX : ∀ i, Measurable fun ω => X ω i)
    (hU : Uᵀ * U = 1) (hPi : U * Uᵀ = Proj)
    (hProjsym : Projᵀ = Proj) (hProjidem : Proj * Proj = Proj)
    (hHW : CenteredHansonWrightBound P X K c)
    (hmean : ∫ ω, (X ω) ⬝ᵥ (Proj *ᵥ X ω) ∂P = q)
    (htrace : Matrix.trace (Proj * Proj) = q) (hnorm : ‖Proj‖ = 1)
    (hK : 0 < K) (hK2 : K ^ 2 ≤ 8 * σ ^ 2)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hμ : normSq μ > hwC2 c * σ ^ 2 *
        (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β)) :
    P.real {ω | normSq (μ + (Uᵀ *ᵥ X ω)) > hwTau K c q α} ≥ 1 - β := by
  let η : Ω → Fin qdim → ℝ := fun ω => Uᵀ *ᵥ X ω
  have hη : VectorSubGaussianAt P η σ := hXsub.transpose_mul U hU
  have hmeasη : ∀ i, Measurable fun ω => η ω i :=
    measurable_mulVec_of_measurable Uᵀ hmeasX
  have hProjherm : Proj.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hProjsym
  have hQeq : ∀ ω, normSq (η ω) = (X ω) ⬝ᵥ (Proj *ᵥ X ω) := by
    intro ω
    have h1 : normSq (Uᵀ *ᵥ X ω) = normSq (U *ᵥ (Uᵀ *ᵥ X ω)) := by
      exact (normSq_mulVec_of_orthonormal_cols U hU (Uᵀ *ᵥ X ω)).symm
    have h2 : U *ᵥ (Uᵀ *ᵥ X ω) = Proj *ᵥ X ω := by
      rw [Matrix.mulVec_mulVec, hPi]
    calc
      normSq (η ω) = normSq (Uᵀ *ᵥ X ω) := rfl
      _ = normSq (U *ᵥ (Uᵀ *ᵥ X ω)) := h1
      _ = normSq (Proj *ᵥ X ω) := by rw [h2]
      _ = (X ω) ⬝ᵥ (Proj *ᵥ X ω) := normSq_mulVec_eq_dotProduct hProjsym hProjidem (X ω)
  have htailX := hw_tail_of_centered hHW Proj hProjherm hmean htrace hnorm
  have htailQ : ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | |normSq (η ω) - q| > t} ≤ hwG K c q t := by
    intro t ht
    have h := htailX t ht
    simpa [hQeq] using h
  have hQmeas : Measurable (fun ω => normSq (η ω)) :=
    measurable_normSq_of_measurable hmeasη
  have hlow := hw_lower_tail_of_bound hQmeas hq hK hc hβ0 hβ1 htailQ
  set sα := Real.log (2 / α)
  set sβ := Real.log (4 / β)
  set D := hwD K c q sα + hwD K c q sβ
  set Dlow := hwD K c q sβ
  have hthr := hw_threshold_bound_8 hσ hK hc hq hK2 hα0 hα1 hβ0 hβ1
  have hx2 : normSq μ > 2 * D + 4 * (hwA σ β) ^ 2 := by
    have : 2 * D + 4 * (hwA σ β) ^ 2
        ≤ hwC2 c * σ ^ 2 *
          (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β) := hthr
    linarith
  have hΛ_nonneg : 0 ≤ Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β := by
    have h1 : 0 ≤ q * gaussLambda2 α β := by
      have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1
      have hx0 : 0 ≤ gaussX0 β := le_of_lt (gaussX0_pos hβ0 hβ1)
      unfold gaussLambda2
      positivity
    have h2 : 0 ≤ gaussLambda2 α β := by
      have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1
      have hx0 : 0 ≤ gaussX0 β := le_of_lt (gaussX0_pos hβ0 hβ1)
      unfold gaussLambda2
      linarith
    have h3 : 0 ≤ Real.sqrt (q * gaussLambda2 α β) := Real.sqrt_nonneg _
    linarith
  have hC2_nonneg : 0 ≤ hwC2 c := by
    unfold hwC2
    exact le_trans (by positivity : 0 ≤ 32 * Real.sqrt (2 / c)) (le_max_left _ _)
  have hμpos : 0 < normSq μ := by
    have hscale_nonneg : 0 ≤ hwC2 c * σ ^ 2 *
        (Real.sqrt (q * gaussLambda2 α β) + gaussLambda2 α β) :=
      mul_nonneg (mul_nonneg hC2_nonneg (sq_nonneg σ)) hΛ_nonneg
    linarith
  have hxpos : 0 < Real.sqrt (normSq μ) := Real.sqrt_pos.mpr hμpos
  have ha : hwA σ β = σ * Real.sqrt (2 * Real.log (2 / β)) := by
    unfold hwA gaussX0
    ring_nf
  have hDrel : hwTau K c q α = D + q - Dlow := by
    unfold hwTau
    dsimp [D, Dlow, sα, sβ]
    ring
  have hres := power_reduction μ η σ (hwA σ β) D q Dlow (hwTau K c q α) β
    (Real.sqrt (normSq μ)) hσ hη hmeasη hβ0 hβ1 rfl hxpos ha hDrel hx2 hlow
  simpa [η] using hres

/-- Power reduction in the centered Hanson–Wright coordinate branch with the
constant `C_*` for `α, β ≤ 1/2`. -/
theorem hw_power_12
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d qdim : ℕ} (X : Ω → Fin d → ℝ) (U : Matrix (Fin d) (Fin qdim) ℝ)
    (Proj : Matrix (Fin d) (Fin d) ℝ) (μ : Fin qdim → ℝ)
    {σ K c q α β : ℝ}
    (hσ : 0 < σ) (hc : 0 < c) (hq : 0 < q)
    (hXsub : VectorSubGaussianAt P X σ)
    (hmeasX : ∀ i, Measurable fun ω => X ω i)
    (hU : Uᵀ * U = 1) (hPi : U * Uᵀ = Proj)
    (hProjsym : Projᵀ = Proj) (hProjidem : Proj * Proj = Proj)
    (hHW : CenteredHansonWrightBound P X K c)
    (hmean : ∫ ω, (X ω) ⬝ᵥ (Proj *ᵥ X ω) ∂P = q)
    (htrace : Matrix.trace (Proj * Proj) = q) (hnorm : ‖Proj‖ = 1)
    (hK : 0 < K) (hK2 : K ^ 2 ≤ 8 * σ ^ 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hμ : normSq μ > hwC c * σ ^ 2 *
        (Real.sqrt (q * gaussLambda α β) + gaussLambda α β)) :
    P.real {ω | normSq (μ + (Uᵀ *ᵥ X ω)) > hwTau K c q α} ≥ 1 - β := by
  have hα1' : α < 1 := by linarith
  have hβ1' : β < 1 := by linarith
  let η : Ω → Fin qdim → ℝ := fun ω => Uᵀ *ᵥ X ω
  have hη : VectorSubGaussianAt P η σ := hXsub.transpose_mul U hU
  have hmeasη : ∀ i, Measurable fun ω => η ω i :=
    measurable_mulVec_of_measurable Uᵀ hmeasX
  have hProjherm : Proj.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hProjsym
  have hQeq : ∀ ω, normSq (η ω) = (X ω) ⬝ᵥ (Proj *ᵥ X ω) := by
    intro ω
    have h1 : normSq (Uᵀ *ᵥ X ω) = normSq (U *ᵥ (Uᵀ *ᵥ X ω)) := by
      exact (normSq_mulVec_of_orthonormal_cols U hU (Uᵀ *ᵥ X ω)).symm
    have h2 : U *ᵥ (Uᵀ *ᵥ X ω) = Proj *ᵥ X ω := by
      rw [Matrix.mulVec_mulVec, hPi]
    calc
      normSq (η ω) = normSq (Uᵀ *ᵥ X ω) := rfl
      _ = normSq (U *ᵥ (Uᵀ *ᵥ X ω)) := h1
      _ = normSq (Proj *ᵥ X ω) := by rw [h2]
      _ = (X ω) ⬝ᵥ (Proj *ᵥ X ω) := normSq_mulVec_eq_dotProduct hProjsym hProjidem (X ω)
  have htailX := hw_tail_of_centered hHW Proj hProjherm hmean htrace hnorm
  have htailQ : ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | |normSq (η ω) - q| > t} ≤ hwG K c q t := by
    intro t ht
    have h := htailX t ht
    simpa [hQeq] using h
  have hQmeas : Measurable (fun ω => normSq (η ω)) :=
    measurable_normSq_of_measurable hmeasη
  have hlow := hw_lower_tail_of_bound hQmeas hq hK hc hβ0 hβ1' htailQ
  set sα := Real.log (2 / α)
  set sβ := Real.log (4 / β)
  set D := hwD K c q sα + hwD K c q sβ
  set Dlow := hwD K c q sβ
  have hthr := hw_threshold_bound_12 hσ hK hc hq hK2 hα0 hα1 hβ0 hβ1
  have hx2 : normSq μ > 2 * D + 4 * (hwA σ β) ^ 2 := by
    have : 2 * D + 4 * (hwA σ β) ^ 2
        ≤ hwC c * σ ^ 2 *
          (Real.sqrt (q * gaussLambda α β) + gaussLambda α β) := hthr
    linarith
  have hΛ_nonneg : 0 ≤ Real.sqrt (q * gaussLambda α β) + gaussLambda α β := by
    have h1 : 0 ≤ q * gaussLambda α β := by
      have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1'
      have hlβ : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 hβ1'
      unfold gaussLambda
      positivity
    have h2 : 0 ≤ gaussLambda α β := by
      have hlα : 0 ≤ logInv α := logInv_nonneg_of_lt_one hα0 hα1'
      have hlβ : 0 ≤ logInv β := logInv_nonneg_of_lt_one hβ0 hβ1'
      unfold gaussLambda
      linarith
    have h3 : 0 ≤ Real.sqrt (q * gaussLambda α β) := Real.sqrt_nonneg _
    linarith
  have hC_nonneg : 0 ≤ hwC c := by
    unfold hwC
    exact le_trans (by positivity : 0 ≤ 32 * Real.sqrt (2 / c)) (le_max_left _ _)
  have hμpos : 0 < normSq μ := by
    have hscale_nonneg : 0 ≤ hwC c * σ ^ 2 *
        (Real.sqrt (q * gaussLambda α β) + gaussLambda α β) :=
      mul_nonneg (mul_nonneg hC_nonneg (sq_nonneg σ)) hΛ_nonneg
    linarith
  have hxpos : 0 < Real.sqrt (normSq μ) := Real.sqrt_pos.mpr hμpos
  have ha : hwA σ β = σ * Real.sqrt (2 * Real.log (2 / β)) := by
    unfold hwA gaussX0
    ring_nf
  have hDrel : hwTau K c q α = D + q - Dlow := by
    unfold hwTau
    dsimp [D, Dlow, sα, sβ]
    ring
  have hres := power_reduction μ η σ (hwA σ β) D q Dlow (hwTau K c q α) β
    (Real.sqrt (normSq μ)) hσ hη hmeasη hβ0 hβ1' rfl hxpos ha hDrel hx2 hlow
  simpa [η] using hres


/-! ### Two-point witness and slack refutation (Section 7.5) -/

/-- The weighted two-point law `P(X = 2) = 1/5`, `P(X = -1/2) = 4/5`. -/
noncomputable def twoPointMeasure : Measure Bool :=
  (ENNReal.ofReal (1 / 5)) • Measure.dirac true +
  (ENNReal.ofReal (4 / 5)) • Measure.dirac false

instance twoPointMeasure_isProbability : IsProbabilityMeasure twoPointMeasure := by
  constructor
  rw [twoPointMeasure]
  simp only [smul_apply, add_apply, Measure.dirac_apply, Set.indicator, Set.mem_univ, ite_true,
    Pi.one_apply]
  norm_num
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The two-point random variable. -/
def twoPointVar (b : Bool) : ℝ := if b then 2 else -(1 / 2)

lemma integral_twoPointMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂twoPointMeasure = (1 / 5) * f true + (4 / 5) * f false := by
  rw [integral_fintype (Integrable.of_finite)]
  have htrue : twoPointMeasure.real {true} = 1 / 5 := by
    rw [twoPointMeasure, measureReal_add_apply (by simp) (by simp)]
    simp [measureReal_ennreal_smul_apply]
  have hfalse : twoPointMeasure.real {false} = 4 / 5 := by
    rw [twoPointMeasure, measureReal_add_apply (by simp) (by simp)]
    simp [measureReal_ennreal_smul_apply]
    norm_num
  rw [Fintype.sum_bool, htrue, hfalse]
  simp

lemma twoPointMean : ∫ b, twoPointVar b ∂twoPointMeasure = 0 := by
  rw [integral_twoPointMeasure]
  simp [twoPointVar]
  norm_num

lemma twoPointSecondMoment : ∫ b, (twoPointVar b) ^ 2 ∂twoPointMeasure = 1 := by
  rw [integral_twoPointMeasure]
  simp [twoPointVar]
  norm_num

lemma twoPointMGF_one_eq :
    ∫ b, Real.exp (1 * twoPointVar b) ∂twoPointMeasure
      = (1 / 5) * Real.exp 2 + (4 / 5) * Real.exp (-(1 / 2)) := by
  rw [integral_twoPointMeasure]
  simp [twoPointVar]

lemma twoPointMGF_one_gt :
    (1 / 5) * Real.exp 2 + (4 / 5) * Real.exp (-(1 / 2)) > Real.exp (1 / 2) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hem : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h := Real.add_one_le_exp (-(1 / 2))
    norm_num at h ⊢
    linarith
  have he_half_lt : Real.exp (1 / 2) < (33 / 20 : ℝ) := by
    rw [Real.exp_half 1, Real.sqrt_lt' (by norm_num)]
    norm_num at he_lt ⊢
    linarith
  nlinarith

lemma twoPoint_not_subGaussian_one :
    ¬ HasSubgaussianMGF twoPointVar (1 : NNReal) twoPointMeasure := by
  intro h
  have hle := h.mgf_le 1
  have hmg : mgf twoPointVar twoPointMeasure 1
      = (1 / 5) * Real.exp 2 + (4 / 5) * Real.exp (-(1 / 2)) := by
    unfold mgf
    rw [twoPointMGF_one_eq]
  have hupper : Real.exp ((1 : NNReal) * (1 : ℝ) ^ 2 / 2) = Real.exp (1 / 2) := by
    norm_num
  rw [hmg, hupper] at hle
  linarith [twoPointMGF_one_gt]

lemma twoPoint_exists_admissible_sigma_gt_one :
    ∃ c : NNReal, 1 < (c : ℝ) ∧ HasSubgaussianMGF twoPointVar c twoPointMeasure := by
  have hmeas : AEMeasurable twoPointVar twoPointMeasure := by
    exact (measurable_of_countable twoPointVar).aemeasurable
  have hb : ∀ᵐ ω ∂twoPointMeasure, twoPointVar ω ∈ Set.Icc (-(1 / 2)) 2 := by
    filter_upwards with ω
    cases ω <;> simp [twoPointVar] <;> norm_num
  have hzero : twoPointMeasure[twoPointVar] = 0 := twoPointMean
  have hH := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hb hzero
  refine ⟨((‖(2 : ℝ) - (-(1 / 2))‖₊ / 2) ^ 2), ?_, hH⟩
  have hval : (((‖(2 : ℝ) - (-(1 / 2))‖₊ / 2) ^ 2 : NNReal) : ℝ) = 25 / 16 := by
    rw [NNReal.coe_pow, NNReal.coe_div]
    have hcoh : ((‖(2 : ℝ) - (-(1 / 2))‖₊ : NNReal) : ℝ) = 5 / 2 := by
      rw [coe_nnNorm, Real.norm_eq_abs]
      norm_num
    rw [hcoh]
    norm_num
  rw [hval]
  norm_num

/-- Ratio of the uncentered `(σ²-1)q` slack term to the claimed `σ²` scale. -/
def slackRatio (q σ Λ : ℝ) : ℝ :=
  2 * (σ ^ 2 - 1) * q / (σ ^ 2 * (Real.sqrt (q * Λ) + Λ))

/-- The slack ratio is unbounded as `q → ∞` for fixed `σ > 1`, `Λ > 0`
(the formal `O`-versus-`Ω` refutation of (P2-6.2)–(P2-6.3)). -/
lemma slackRatio_unbounded {σ Λ : ℝ} (hσ : 1 < σ) (hΛ : 0 < Λ) :
    ∀ B : ℝ, ∃ q : ℝ, 1 ≤ q ∧ B < slackRatio q σ Λ := by
  intro B
  set c := 2 * (σ ^ 2 - 1) / σ ^ 2
  have hσpos : 0 < σ := by linarith
  have hσ2pos : 0 < σ ^ 2 := sq_pos_of_pos hσpos
  have hcpos : 0 < c := by
    dsimp [c]
    apply div_pos
    · nlinarith [sq_pos_of_pos hσpos]
    · exact hσ2pos
  set M := 2 * Real.sqrt Λ * max B 0 / c
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  let q : ℝ := max 1 (max Λ (M ^ 2 + 1))
  have hq1 : 1 ≤ q := le_max_left _ _
  have hqΛ : Λ ≤ q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hqM2 : M ^ 2 + 1 ≤ q := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq1
  have hq_gt_M2 : M ^ 2 < q := by linarith
  have hq_nonneg : 0 ≤ q := le_of_lt hq_pos
  have hsqrtq_gt_M : M < Real.sqrt q := by
    rw [Real.lt_sqrt hM_nonneg]
    exact hq_gt_M2
  have hsqrtΛpos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  let s : ℝ := Real.sqrt (q * Λ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hq_pos hΛ)
  have hΛ_le_s : Λ ≤ s := by
    dsimp [s]
    have hsq : Λ ^ 2 ≤ q * Λ := by nlinarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt hΛ)] at h
  have hden_le : s + Λ ≤ 2 * s := by linarith
  have hdiv_le : q / (2 * s) ≤ q / (s + Λ) := by
    apply div_le_div_of_nonneg_left (le_of_lt hq_pos)
    · positivity
    · linarith
  have hratio : slackRatio q σ Λ = c * (q / (s + Λ)) := by
    unfold slackRatio
    dsimp [c, s]
    have hσ2ne : σ ^ 2 ≠ 0 := ne_of_gt hσ2pos
    have hdenne : Real.sqrt (q * Λ) + Λ ≠ 0 := by positivity
    field_simp [hσ2ne, hdenne]
  have hratio_ge : c * (q / (2 * s)) ≤ slackRatio q σ Λ := by
    rw [hratio]
    exact mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hcpos)
  have hqsq : q = Real.sqrt q * Real.sqrt q := by
    have h := Real.sq_sqrt (le_of_lt hq_pos)
    calc
      q = Real.sqrt q ^ 2 := h.symm
      _ = Real.sqrt q * Real.sqrt q := by ring
  have hs_eq : s = Real.sqrt q * Real.sqrt Λ := by
    dsimp [s]
    exact Real.sqrt_mul (le_of_lt hq_pos) Λ
  have hqdiv_eq : q / (2 * s) = Real.sqrt q / (2 * Real.sqrt Λ) := by
    rw [hs_eq]
    nth_rewrite 1 [hqsq]
    have hqne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
    have hΛne : Real.sqrt Λ ≠ 0 := ne_of_gt hsqrtΛpos
    field_simp [hqne, hΛne]
  have hMQlt : (c / 2) * (M / Real.sqrt Λ)
      < (c / 2) * (Real.sqrt q / Real.sqrt Λ) := by
    have hposc : 0 < c / (2 * Real.sqrt Λ) := by positivity
    have hstep := mul_lt_mul_of_pos_left hsqrtq_gt_M hposc
    calc
      (c / 2) * (M / Real.sqrt Λ) = (c / (2 * Real.sqrt Λ)) * M := by
        field_simp [ne_of_gt hsqrtΛpos]
      _ < (c / (2 * Real.sqrt Λ)) * Real.sqrt q := hstep
      _ = (c / 2) * (Real.sqrt q / Real.sqrt Λ) := by
        field_simp [ne_of_gt hsqrtΛpos]
  have hMval : (c / 2) * (M / Real.sqrt Λ) = max B 0 := by
    dsimp [M]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtΛpos]
  have hMB : B ≤ (c / 2) * (M / Real.sqrt Λ) := by
    rw [hMval]
    exact le_max_left _ _
  refine ⟨q, hq1, ?_⟩
  calc
    B ≤ (c / 2) * (M / Real.sqrt Λ) := hMB
    _ < (c / 2) * (Real.sqrt q / Real.sqrt Λ) := hMQlt
    _ = c * (q / (2 * s)) := by rw [hqdiv_eq]; ring
    _ ≤ slackRatio q σ Λ := hratio_ge

end

end LeanProofs.Prop1
