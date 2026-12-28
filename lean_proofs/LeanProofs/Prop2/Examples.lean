import LeanProofs.Prop2.Part1
import LeanProofs.Prop2.Part2

/-! # Proposition 2: non-vacuity witnesses

This file contains:
* `example_II_8_4_witness`: a concrete unpinned example with nonzero `c`
  illustrating Lemma II.8.1 and Example II.8.4 (exact quadratic drift with zero
  edge disagreement).
* `part1_positive_instance`: a concrete satisfaction of the repaired Part 1
  contraction theorem.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open Matrix MeasureTheory ProbabilityTheory
open LeanProofs.Theorem1
open scoped Matrix BigOperators ENNReal

namespace LeanProofs.Prop2

/-! ## Example II.8.4: exact drift with zero disagreement and nonzero `c` -/

noncomputable def exDelta : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 0

noncomputable def exL : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

lemma Lmat_ex : Lmat exDelta (1 : Matrix (Fin 1) (Fin 1) ℝ) = exL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, exDelta, exL, Matrix.mul_apply, Fin.sum_univ_two]

lemma LbarMat_ex :
    LbarMat exDelta (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = exL := by
  rw [LbarMat, matInvSqrt_one_fin2, Matrix.one_mul, Matrix.mul_one, Lmat_ex]

lemma exL_mulVec (x : Fin 2 → ℝ) :
    exL *ᵥ x = fun i => if i = 0 then x 0 else 0 := by
  ext i
  fin_cases i <;> simp [exL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma exDelta_mulVec (x : Fin 2 → ℝ) :
    exDelta *ᵥ x = fun _ : Fin 1 => x 0 := by
  ext i
  fin_cases i
  simp [exDelta, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def exV : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
def exX0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
def exX : ℕ → Fin 2 → ℝ := fun t i => if i = 0 then 1 else (t : ℝ)
def exS : ℕ → Fin 2 → ℝ := fun _ => exV
def exG : ℕ → ℝ := fun _ => 1
def exXi : ℕ → Fin 2 → ℝ := fun _ _ => 0
def exC : Fin 1 → ℝ := fun _ => 1

lemma exDeltaT_mulVec_exC : exDeltaᵀ *ᵥ exC = exX0 := by
  ext i
  fin_cases i <;> simp [exDelta, exC, exX0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma exV_e2 : e2 exV = 1 := by
  rw [e2_eq_sum_sq]
  simp [exV, Fin.sum_univ_two]

lemma exV_in_kernel :
    LbarMat exDelta (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ exV = 0 := by
  rw [LbarMat_ex, exL_mulVec]
  ext i
  fin_cases i <;> simp [exV]

lemma exV_edge_zero : exDelta *ᵥ exV = 0 := by
  rw [exDelta_mulVec]
  ext i
  fin_cases i
  simp [exV]

lemma ex_recurrence : ∀ t : ℕ,
    exX (t + 1) = exX t -
      (1 : ℝ) • (((1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
        (Lmat exDelta (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ exX t -
          exDeltaᵀ *ᵥ
            (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ exC))) +
      (1 * exG t) • exS t + exXi t := by
  intro t
  rw [inv_one_fin2, inv_one_fin1]
  simp only [Matrix.one_mulVec]
  rw [Lmat_ex, exDeltaT_mulVec_exC, exL_mulVec]
  have hLx : (fun i : Fin 2 => if i = 0 then exX t 0 else 0) = exX0 := by
    ext i; fin_cases i <;> simp [exX, exX0]
  rw [hLx]
  ext i
  fin_cases i <;> simp [exX, exS, exG, exXi, exV]

lemma ex_edgeW_zero : ∀ t : ℕ, edgeW exDelta exC (exX t) = 0 := by
  intro t
  rw [edgeW, exDelta_mulVec]
  ext i
  fin_cases i
  simp [exC, exX]

lemma ex_edgeEnergy_zero : ∀ t : ℕ,
    edgeEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) (edgeW exDelta exC (exX t)) = 0 := by
  intro t
  rw [ex_edgeW_zero t]
  simp [edgeEnergy]

lemma ex_whitened_norm : ∀ t : ℕ,
    e2 (matSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (exX t - exX0)) =
      (t : ℝ) ^ 2 := by
  intro t
  have hsqrt : matSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matSqrt, cfcM]
  rw [hsqrt, Matrix.one_mulVec]
  rw [e2_eq_sum_sq]
  simp [exX, exX0, Fin.sum_univ_two]

lemma ex_persistence : ∀ t : ℕ,
    (1 : ℝ) * (1 : ℝ) ≤ exG t * (exS t ⬝ᵥ exV) := by
  intro t
  simp [exG, exS, exV, dotProduct, Fin.sum_univ_two]

lemma ex_accumulated : ∀ t : ℕ,
    enorm (∑ j ∈ Finset.range t, (1 * exG j) • exS j) = (t : ℝ) := by
  intro t
  have hsum : (∑ j ∈ Finset.range t, (1 * exG j) • exS j) =
      (t : ℝ) • exV := by
    simp only [exG, exS, one_mul]
    rw [Finset.sum_const, Finset.card_range]
    ext i
    simp [nsmul_eq_mul, smul_eq_mul]
  rw [hsum]
  have hv : enorm exV = 1 := by
    unfold enorm
    rw [exV_e2]
    simp
  rw [enorm_smul, hv, mul_one]
  exact abs_of_nonneg (Nat.cast_nonneg t)

lemma ex_initial_matches :
    exDelta *ᵥ exX0 = exC := by
  rw [exDelta_mulVec]
  ext i
  fin_cases i
  simp [exX0, exC]

lemma ex_nonzero_c : exC 0 = 1 ∧ exC 0 ≠ 0 := by
  simp [exC]

/-- Example II.8.4 witness: nonzero `c = δ x₀`, kernel-aligned persistence
at `κ = 1`, zero edge disagreement, and exact quadratic drift `t²`. -/
theorem example_II_8_4_witness :
    e2 exV = 1 ∧
    LbarMat exDelta (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ exV = 0 ∧
    exDelta *ᵥ exV = 0 ∧
    exDelta *ᵥ exX0 = exC ∧
    exC 0 ≠ 0 ∧
    (∀ t : ℕ, edgeW exDelta exC (exX t) = 0) ∧
    (∀ t : ℕ, edgeEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (edgeW exDelta exC (exX t)) = 0) ∧
    (∀ t : ℕ, e2 (matSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      (exX t - exX0)) = (t : ℝ) ^ 2) ∧
    (∀ t : ℕ, (1 : ℝ) * (1 : ℝ) ≤ exG t * (exS t ⬝ᵥ exV)) ∧
    (∀ t : ℕ, enorm (∑ j ∈ Finset.range t, (1 * exG j) • exS j) = (t : ℝ)) := by
  refine ⟨exV_e2, exV_in_kernel, exV_edge_zero, ex_initial_matches,
    (ex_nonzero_c).2, ex_edgeW_zero, ex_edgeEnergy_zero, ex_whitened_norm,
    ex_persistence, ex_accumulated⟩

/-! ## Positive instance for the repaired Part 1 theorem -/

noncomputable def unitMeasure : Measure Unit := Measure.dirac ()

instance unitMeasure_prob : IsProbabilityMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℕ (⊥ : MeasurableSpace Unit) bot_le

lemma stronglyMeasurable_unit {m' : MeasurableSpace Unit} (f : Unit → ℝ) :
    StronglyMeasurable[m'] f := by
  have h : f = fun _ : Unit => f () := by
    funext ω
    cases ω
    rfl
  rw [h]
  exact stronglyMeasurable_const

noncomputable def posX : ℕ → Unit → Fin 1 → ℝ := fun t _ =>
  ((1/2 : ℝ) ^ t) • unit1

noncomputable def posS : ℕ → Unit → Fin 1 → ℝ := fun _ _ => 0
noncomputable def posG : ℕ → Unit → ℝ := fun _ _ => 0
noncomputable def posXi : ℕ → Unit → Fin 1 → ℝ := fun _ _ => 0

lemma pos_recurrence : ∀ t ω,
    posX (t + 1) ω = posX t ω -
      (1/2 : ℝ) • (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
        (Lmat (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            posX t ω -
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ
            (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ (0 : Fin 1 → ℝ)))) +
      ((1/2 : ℝ) * posG t ω) • posS t ω + posXi t ω := by
  intro t ω
  rw [inv_one_fin1, Lmat_one_one, Matrix.one_mulVec, Matrix.mulVec_zero,
    Matrix.one_mulVec]
  simp only [posX, posS, posG, posXi, smul_zero, mul_zero, add_zero, zero_add,
    Matrix.mulVec_zero, sub_zero]
  rw [smul_smul, ← sub_smul]
  congr 1
  rw [pow_succ]
  ring

lemma pos_norm : ∀ t ω,
    e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      (posX t ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) = ((1/2 : ℝ) ^ t) ^ 2 := by
  intro t ω
  rw [pinVec_one_zero, matSqrt_one_fin1, Matrix.one_mulVec, sub_zero, posX,
    e2_smul]
  have hu : e2 (unit1 : Fin 1 → ℝ) = 1 := by
    rw [e2_eq_sum_sq]
    simp [unit1]
  rw [hu]
  ring

lemma pos_integral : ∀ t : ℕ,
    (∫ ω, e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      (posX t ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) ∂unitMeasure) =
      ((1/2 : ℝ) ^ t) ^ 2 := by
  intro t
  have hfun : (fun ω : Unit => e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      (posX t ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0))) =
      fun _ => ((1/2 : ℝ) ^ t) ^ 2 := by
    funext ω
    exact pos_norm t ω
  rw [hfun, integral_const, probReal_univ, one_smul]

lemma part1_positive_instance_bound :
    ∀ t : ℕ, (∫ ω, e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        (posX t ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) ∂unitMeasure) ≤
      (1 - (1/2 : ℝ) * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ t *
        (∫ ω, e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          (posX 0 ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) ∂unitMeasure) +
        0 ^ 2 / (lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ 2 +
        0 ^ 2 / ((1/2 : ℝ) * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) := by
  have hlam : lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) = 1 := LbarMat_one_lambda.1
  have hmax : lambdamax (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) = 1 := LbarMat_one_lambda.2
  refine pinned_contraction (F := unitFiltration)
    (δ := 1) (Sig := 1) (D := 1) (c := 0)
    (hSig := posDef_one) (hD := posDef_one) ?_ (by norm_num) ?_
    (by norm_num) (by norm_num) pos_recurrence
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hlam]; norm_num
  · rw [hmax]; norm_num
  · intro t i
    exact stronglyMeasurable_unit (fun ω : Unit => posX t ω i)
  · intro t i
    exact stronglyMeasurable_unit (fun ω : Unit => posS t ω i)
  · intro t
    exact stronglyMeasurable_unit (fun ω : Unit => posG t ω)
  · intro t
    apply Filter.Eventually.of_forall
    intro ω
    simp [posS, posG, normD]
  · intro t i
    exact stronglyMeasurable_unit (fun ω : Unit => posXi t ω i)
  · intro t i
    have hzero : (fun ω : Unit => posXi t ω i) = 0 := by
      funext ω
      simp [posXi]
    rw [hzero, condExp_zero]
  · intro t
    have hzero : (fun ω : Unit => normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (posXi t ω) ^ 2) = 0 := by
      funext ω
      simp [posXi, normD]
    rw [hzero, condExp_zero]
    exact Filter.Eventually.of_forall (fun _ => by simp)
  · intro t
    exact Integrable.of_finite
  · intro t
    exact Integrable.of_finite

theorem part1_positive_instance :
    (∀ t : ℕ, (∫ ω, e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        (posX t ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) ∂unitMeasure) =
      ((1/2 : ℝ) ^ t) ^ 2) ∧
    (∀ t : ℕ, ((1/2 : ℝ) ^ t) ^ 2 ≤
      ((1/2 : ℝ) ^ t) ^ 2) ∧
    (∀ t : ℕ, (∫ ω, e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        (posX t ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) ∂unitMeasure) ≤
      (1 - (1/2 : ℝ) * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ t *
        (∫ ω, e2 (matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          (posX 0 ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)) ∂unitMeasure) +
        0 ^ 2 / (lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ 2 +
        0 ^ 2 / ((1/2 : ℝ) * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1))) := by
  refine ⟨pos_integral, ?_, part1_positive_instance_bound⟩
  intro t
  exact le_rfl

end LeanProofs.Prop2
