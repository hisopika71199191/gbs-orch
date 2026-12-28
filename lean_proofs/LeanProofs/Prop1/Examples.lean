import LeanProofs.Prop1.Part3
import LeanProofs.Prop1.Part2

/-! # Proposition 1, concrete non-vacuity witnesses -/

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

/-- Concrete `(m, n) = (1, 1)` positive-definite covariance matrix. -/
def exSig : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := 1

/-- Concrete full-column-rank design vector. -/
def exδ : Matrix (Fin (1 + 1)) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0

lemma exSig_posDef : exSig.PosDef := by
  simpa [exSig] using (Matrix.PosDef.one (n := Fin (1 + 1)) (R := ℝ))

lemma exδ_full : FullColumnRank exδ := by
  intro v hv
  funext j
  have h0 := congrFun hv (0 : Fin (1 + 1))
  have hcalc : (exδ *ᵥ v) 0 = v 0 := by
    simp [exδ, Matrix.mulVec, dotProduct]
  have hv0 : v 0 = 0 := by
    rw [← hcalc]
    exact h0
  fin_cases j
  simpa using hv0

example : ∃ U : Matrix (Fin (1 + 1)) (Fin 1) ℝ,
    Uᵀ * U = 1 ∧ U * Uᵀ = PiPerp exSig exδ :=
  exists_isometric_factor exSig exδ exSig_posDef exδ_full

example : Matrix.trace (PiPerp exSig exδ) = 1 :=
  trace_PiPerp exSig exδ exSig_posDef exδ_full

example : (LII exSig exδ).PosDef :=
  LII_posDef exSig exδ exSig_posDef exδ_full

/-- Non-vacuity witness for the strict HKZ hypothesis (zero vector, `σ = 0`). -/
example : HsuKakadeZhangBound (Measure.dirac ())
    (fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) 0 := by
  intro A hA t ht
  have hE : {u : Unit | ((fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) u) ⬝ᵥ
      (A *ᵥ ((fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) u)) >
        0 ^ 2 * (Matrix.trace A + 2 * Real.sqrt (Matrix.trace (A * A) * t) +
          2 * ‖A‖ * t)} = ∅ := by
    ext u
    simp [Matrix.mulVec_zero]
  rw [hE]
  have hzero : (Measure.dirac ()).real (∅ : Set Unit) = 0 := by
    rw [measureReal_def, measure_empty, ENNReal.toReal_zero]
  rw [hzero]
  exact le_of_lt (Real.exp_pos (-t))

/-- Non-vacuity witness for the centered Hanson–Wright bound (zero vector). -/
example : CenteredHansonWrightBound (Measure.dirac ())
    (fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro A hA t ht
  have hE : {u : Unit | |((fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) u) ⬝ᵥ
      (A *ᵥ ((fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) u)) -
        ∫ u', ((fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) u') ⬝ᵥ
          (A *ᵥ ((fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) u')) ∂(Measure.dirac ())| > t} = ∅ := by
    ext u
    simp [Matrix.mulVec_zero]
    linarith [ht]
  rw [hE]
  have hzero : (Measure.dirac ()).real (∅ : Set Unit) = 0 := by
    rw [measureReal_def, measure_empty, ENNReal.toReal_zero]
  rw [hzero]
  exact le_of_lt (by positivity)

/-- Non-vacuity witness for vector sub-Gaussianity (`σ = 0`, zero vector). -/
example : VectorSubGaussianAt (Measure.dirac ())
    (fun _ : Unit => fun _ : Fin 1 => (0 : ℝ)) 0 := by
  refine ⟨le_rfl, fun v => ?_⟩
  have hzero : HasSubgaussianMGF (fun _ : Unit => (0 : ℝ)) (0 : NNReal)
      (Measure.dirac ()) := HasSubgaussianMGF.fun_zero
  have hc : (⟨0 ^ 2 * normSq v, mul_nonneg (sq_nonneg 0) (normSq_nonneg v)⟩ : NNReal) = 0 := by
    ext
    simp
  rw [hc]
  refine hzero.congr ?_
  filter_upwards with ω
  simp [dotProduct]

end

end LeanProofs.Prop1
