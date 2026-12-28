import Mathlib
import LeanProofs.Prop2.Algebra

/-! # Proposition 2, Part 1: stochastic contraction and literal counterexamples

This file develops the measure-theoretic repaired stochastic contraction theorem
and the literal counterexamples for the sycophancy proposition.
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

section Uniform
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]


lemma uniformOn_univ_real_singleton (x : Ω) :
    (uniformOn (Set.univ : Set Ω)).real {x} = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [Measure.real, uniformOn_univ]
  rw [Measure.count_singleton]
  rw [ENNReal.toReal_div]
  norm_num

lemma integral_uniformOn_fin [Nonempty Ω] (f : Ω → ℝ) :
    ∫ ω : Ω, f ω ∂(uniformOn (Set.univ : Set Ω)) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω := by
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [uniformOn_univ_real_singleton]
  simp [smul_eq_mul]


end Uniform

noncomputable def pinVec {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) : Fin n → ℝ :=
  (Lmat δ Sig)⁻¹ *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c))

lemma matSqrt_mul_inv_eq_matInvSqrt {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    matSqrt D * D⁻¹ = matInvSqrt D := by
  calc matSqrt D * D⁻¹
      = matSqrt D * (matInvSqrt D * matInvSqrt D) := by
          rw [matInvSqrt_mul_self D hD]
    _ = (matSqrt D * matInvSqrt D) * matInvSqrt D := by rw [Matrix.mul_assoc]
    _ = 1 * matInvSqrt D := by rw [matSqrt_mul_matInvSqrt D hD]
    _ = matInvSqrt D := by rw [Matrix.one_mul]

lemma matSqrt_mul_inv_mul_Lmat {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    matSqrt D * (D⁻¹ * Lmat δ Sig) = LbarMat δ Sig D * matSqrt D := by
  calc matSqrt D * (D⁻¹ * Lmat δ Sig)
      = (matSqrt D * D⁻¹) * Lmat δ Sig := by rw [Matrix.mul_assoc]
    _ = matInvSqrt D * Lmat δ Sig := by rw [matSqrt_mul_inv_eq_matInvSqrt hD]
    _ = (matInvSqrt D * Lmat δ Sig) * 1 := by rw [Matrix.mul_one]
    _ = (matInvSqrt D * Lmat δ Sig) * (matInvSqrt D * matSqrt D) := by
          rw [matInvSqrt_mul_matSqrt D hD]
    _ = ((matInvSqrt D * Lmat δ Sig) * matInvSqrt D) * matSqrt D := by
          rw [← Matrix.mul_assoc]
    _ = LbarMat δ Sig D * matSqrt D := rfl

lemma matSqrt_mul_inv_mul_Lmat' {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    matSqrt D * D⁻¹ * Lmat δ Sig = LbarMat δ Sig D * matSqrt D := by
  rw [matSqrt_mul_inv_eq_matInvSqrt hD]
  calc matInvSqrt D * Lmat δ Sig
      = (matInvSqrt D * Lmat δ Sig) * 1 := by rw [Matrix.mul_one]
    _ = (matInvSqrt D * Lmat δ Sig) * (matInvSqrt D * matSqrt D) := by
          rw [matInvSqrt_mul_matSqrt D hD]
    _ = ((matInvSqrt D * Lmat δ Sig) * matInvSqrt D) * matSqrt D := by
          rw [← Matrix.mul_assoc]
    _ = LbarMat δ Sig D * matSqrt D := rfl

lemma matSqrt_mulVec_Dinv_mulVec_Lmat {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (y : Fin n → ℝ) :
    matSqrt D *ᵥ (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ y)) =
      LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ y) := by
  rw [Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec]
  rw [matSqrt_mul_inv_mul_Lmat' (Sig := Sig) δ hD]
  rw [Matrix.mulVec_mulVec]

lemma Lmat_eq_matSqrt_mul_Lbar_mul_matSqrt {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    Lmat δ Sig = matSqrt D * LbarMat δ Sig D * matSqrt D := by
  unfold LbarMat
  symm
  calc matSqrt D * (matInvSqrt D * Lmat δ Sig * matInvSqrt D) * matSqrt D
      = (matSqrt D * matInvSqrt D) * Lmat δ Sig * (matInvSqrt D * matSqrt D) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * Lmat δ Sig * 1 := by
          rw [matSqrt_mul_matInvSqrt D hD, matInvSqrt_mul_matSqrt D hD]
    _ = Lmat δ Sig := by simp

lemma Lmat_posDef_of_lambda1_pos {m n : ℕ} [NeZero n] (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) (hlam : 0 < lambda1 (LbarMat δ Sig D)) :
    (Lmat δ Sig).PosDef := by
  have hLbar_psd : (LbarMat δ Sig D).PosSemidef := LbarMat_posSemidef δ hSig hD
  have hLbar_pd : (LbarMat δ Sig D).PosDef := posDef_of_lambda1_pos hLbar_psd hlam
  have hL_herm : (Lmat δ Sig).IsHermitian := (Lmat_posSemidef δ hSig).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hL_herm ?_
  intro x hx
  change 0 < x ⬝ᵥ (Lmat δ Sig *ᵥ x)
  let y : Fin n → ℝ := matSqrt D *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy
    have h1 : matInvSqrt D *ᵥ y = 0 := by rw [hy, Matrix.mulVec_zero]
    have h2 : x = matInvSqrt D *ᵥ (matSqrt D *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, matInvSqrt_mul_matSqrt D hD, Matrix.one_mulVec]
    rw [← h2] at h1
    exact hx h1
  have hLx : Lmat δ Sig *ᵥ x =
      matSqrt D *ᵥ (LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ x)) := by
    rw [Lmat_eq_matSqrt_mul_Lbar_mul_matSqrt (Sig := Sig) δ hD]
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec]
  have hdot : x ⬝ᵥ (Lmat δ Sig *ᵥ x) = y ⬝ᵥ (LbarMat δ Sig D *ᵥ y) := by
    rw [hLx]
    let z : Fin n → ℝ := LbarMat δ Sig D *ᵥ y
    change x ⬝ᵥ (matSqrt D *ᵥ z) = y ⬝ᵥ z
    have h1 := dot_mulVec_assoc (matSqrt D) x z
    rw [matSqrt_transpose D] at h1
    exact h1.symm
  rw [hdot]
  exact hLbar_pd.dotProduct_mulVec_pos hy_ne

lemma Lmat_mulVec_pin {m n : ℕ} [NeZero n] (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) (hlam : 0 < lambda1 (LbarMat δ Sig D))
    (c : Fin m → ℝ) :
    Lmat δ Sig *ᵥ pinVec δ Sig c = δᵀ *ᵥ (Sig⁻¹ *ᵥ c) := by
  have hpd := Lmat_posDef_of_lambda1_pos δ hSig hD hlam
  have hunit : IsUnit (Lmat δ Sig).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hmul : Lmat δ Sig * (Lmat δ Sig)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  unfold pinVec
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]


lemma matSqrt_rec_step {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) {η : ℝ} (z : Fin n → ℝ) :
    matSqrt D *ᵥ (z - η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ z))) =
      Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ z) := by
  have h1 : matSqrt D *ᵥ (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ z)) =
      LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ z) :=
    matSqrt_mulVec_Dinv_mulVec_Lmat (Sig := Sig) δ hD z
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1, Mmat]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma whitened_recursion {m n : ℕ} [NeZero n]
    (δ : Matrix (Fin m) (Fin n) ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (c : Fin m → ℝ)
    (hSig : Sig.PosDef) (hD : D.PosDef) (hlam : 0 < lambda1 (LbarMat δ Sig D))
    {η : ℝ} {x s ξ : ℕ → Fin n → ℝ} {γ : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = x t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t) • s t + ξ t) :
    ∀ t, matSqrt D *ᵥ (x (t + 1) - pinVec δ Sig c) =
      Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ (x t - pinVec δ Sig c)) +
      (η * γ t) • (matSqrt D *ᵥ s t) + matSqrt D *ᵥ ξ t := by
  intro t
  let pin : Fin n → ℝ := pinVec δ Sig c
  have hLpin : Lmat δ Sig *ᵥ pin = δᵀ *ᵥ (Sig⁻¹ *ᵥ c) := by
    exact Lmat_mulVec_pin δ hSig hD hlam c
  have hxsub : Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c) =
      Lmat δ Sig *ᵥ (x t - pin) := by
    rw [Matrix.mulVec_sub, hLpin]
  have hrec' : x (t + 1) - pin = (x t - pin) -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ (x t - pin))) + (η * γ t) • s t + ξ t := by
    rw [hrec t, hxsub]
    abel
  rw [hrec']
  let z : Fin n → ℝ := x t - pin
  change matSqrt D *ᵥ ((z - η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ z))) +
    (η * γ t) • s t + ξ t) =
    Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ z) +
      (η * γ t) • (matSqrt D *ᵥ s t) + matSqrt D *ᵥ ξ t
  rw [Matrix.mulVec_add, Matrix.mulVec_add]
  rw [matSqrt_rec_step (Sig := Sig) δ hD (η := η) z]
  rw [Matrix.mulVec_smul]


lemma young_two_mul_le {β U V : ℝ} (hβ : 0 < β) :
    2 * U * V ≤ β * U ^ 2 + V ^ 2 / β := by
  have hR : (β * U ^ 2 + V ^ 2 / β) * β = (β * U) ^ 2 + V ^ 2 := by
    field_simp [ne_of_gt hβ]
  have hsq : 0 ≤ (β * U - V) ^ 2 := sq_nonneg _
  have hmul : 2 * U * V * β ≤ (β * U ^ 2 + V ^ 2 / β) * β := by
    rw [hR]
    nlinarith [hsq]
  exact le_of_mul_le_mul_right hmul hβ

lemma e2_M_add_smul_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : ℝ} (hη0 : 0 < η)
    (hηle : η * lambdamax A ≤ 1) (hlam : 0 < lambda1 A)
    {ρ : ℝ} (hρdef : ρ = 1 - η * lambda1 A) (hρpos : 0 < ρ)
    {γmax : ℝ} (hγmax : 0 ≤ γmax) {z s : Fin n → ℝ} {γ : ℝ}
    (hγ : |γ| ≤ γmax) (hs : enorm s ≤ 1) :
    e2 (Mmat η A *ᵥ z + (η * γ) • s) ≤
      ρ * e2 z + η ^ 2 * γmax ^ 2 / (1 - ρ) := by
  let a : Fin n → ℝ := Mmat η A *ᵥ z
  let b : Fin n → ℝ := (η * γ) • s
  have hρ_lt : ρ < 1 := by
    rw [hρdef]
    have : 0 < η * lambda1 A := mul_pos hη0 hlam
    linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hβpos : 0 < (1 - ρ) / ρ := div_pos h1ρ hρpos
  have ha_en : enorm a ≤ ρ * enorm z := by
    have h := enorm_Mmat_le hA hη0 hηle z
    simpa [a, hρdef] using h
  have hb_en : enorm b ≤ η * γmax := by
    have h1 : enorm b = |η * γ| * enorm s := by
      simp [b, enorm_smul]
    rw [h1]
    have hηabs : |η * γ| = η * |γ| := by
      rw [abs_mul, abs_of_pos hη0]
    rw [hηabs]
    have h1' : η * |γ| * enorm s ≤ η * γmax * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hγ hη0.le
      · exact hs
      · exact enorm_nonneg s
      · exact mul_nonneg hη0.le hγmax
    nlinarith
  have hcross : 2 * (a ⬝ᵥ b) ≤ 2 * (enorm a * enorm b) := by
    have h := dot_le_enorm_mul_enorm a b
    linarith
  have ha_en2 : enorm a ^ 2 ≤ (ρ * enorm z) ^ 2 := by
    exact pow_le_pow_left₀ (enorm_nonneg a) ha_en 2
  have hb_en2 : enorm b ^ 2 ≤ (η * γmax) ^ 2 := by
    exact pow_le_pow_left₀ (enorm_nonneg b) hb_en 2
  have hkey : e2 a + 2 * (a ⬝ᵥ b) + e2 b ≤
      (1 + (1 - ρ) / ρ) * (enorm a) ^ 2 + (1 + ρ / (1 - ρ)) * (enorm b) ^ 2 := by
    have hY := young_two_mul_le hβpos (U := enorm a) (V := enorm b)
    have hVdiv : (enorm b) ^ 2 / ((1 - ρ) / ρ) = ρ / (1 - ρ) * (enorm b) ^ 2 := by
      field_simp [ne_of_gt h1ρ, ne_of_gt hρpos]
    have hb2 : e2 b = (enorm b) ^ 2 := (enorm_sq b).symm
    have ha2 : e2 a = (enorm a) ^ 2 := (enorm_sq a).symm
    have hcross' := hcross
    nlinarith [hY, hVdiv, ha2, hb2, hcross']
  have hsimp1 : 1 + (1 - ρ) / ρ = 1 / ρ := by
    field_simp [ne_of_gt hρpos]; ring
  have hsimp2 : 1 + ρ / (1 - ρ) = 1 / (1 - ρ) := by
    field_simp [ne_of_gt h1ρ]; ring
  have hmain1 : (1 + (1 - ρ) / ρ) * (enorm a) ^ 2 ≤ ρ * e2 z := by
    rw [hsimp1]
    have hρ2 : (1 / ρ) * (enorm a) ^ 2 ≤ (1 / ρ) * (ρ * enorm z) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ha_en2
    have heq : (1 / ρ) * (ρ * enorm z) ^ 2 = ρ * e2 z := by
      rw [mul_pow, enorm_sq]
      field_simp [ne_of_gt hρpos]
    nlinarith
  have hmain2 : (1 + ρ / (1 - ρ)) * (enorm b) ^ 2 ≤ η ^ 2 * γmax ^ 2 / (1 - ρ) := by
    rw [hsimp2]
    have h1 : (1 / (1 - ρ)) * (enorm b) ^ 2 ≤ (1 / (1 - ρ)) * (η * γmax) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hb_en2
    have heq : (1 / (1 - ρ)) * (η * γmax) ^ 2 = η ^ 2 * γmax ^ 2 / (1 - ρ) := by
      field_simp [ne_of_gt h1ρ]
    nlinarith
  have hsum : e2 (a + b) = e2 a + 2 * (a ⬝ᵥ b) + e2 b := e2_add_eq a b
  have hab : a + b = Mmat η A *ᵥ z + (η * γ) • s := rfl
  rw [← hab, hsum]
  nlinarith [hkey, hmain1, hmain2]


section Prob
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma stronglyMeasurable_coord_mulVec {n m : ℕ} {m' : MeasurableSpace Ω}
    {A : Matrix (Fin n) (Fin m) ℝ}
    {f : Ω → Fin m → ℝ} (hf : ∀ j, StronglyMeasurable[m'] (fun ω => f ω j))
    (i : Fin n) :
    StronglyMeasurable[m'] (fun ω => (A *ᵥ f ω) i) := by
  have hsum : StronglyMeasurable[m']
      (fun ω => ∑ j, A i j * f ω j) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro j _
    have hconst : StronglyMeasurable[m'] (fun _ : Ω => A i j) := stronglyMeasurable_const
    exact hconst.mul (hf j)
  simpa [Matrix.mulVec, dotProduct] using hsum

lemma stronglyMeasurable_e2 {n : ℕ} {m' : MeasurableSpace Ω} {z : Ω → Fin n → ℝ}
    (hz : ∀ i, StronglyMeasurable[m'] (fun ω => z ω i)) :
    StronglyMeasurable[m'] (fun ω => e2 (z ω)) := by
  have h : (fun ω : Ω => e2 (z ω)) = fun ω => ∑ i, z ω i * z ω i := by
    funext ω; rw [e2_eq_sum]
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun i _ => (hz i).mul (hz i))

lemma stronglyMeasurable_enorm {n : ℕ} {m' : MeasurableSpace Ω} {z : Ω → Fin n → ℝ}
    (hz : ∀ i, StronglyMeasurable[m'] (fun ω => z ω i)) :
    StronglyMeasurable[m'] (fun ω => enorm (z ω)) := by
  unfold enorm
  exact Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_e2 hz)


lemma sq_le_e2 {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : (z i) ^ 2 ≤ e2 z := by
  rw [e2_eq_sum_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)

lemma integrable_coord_mul_of_e2 {n : ℕ} {f g : Ω → Fin n → ℝ}
    (hf : Integrable (fun ω => e2 (f ω)) μ)
    (hg : Integrable (fun ω => e2 (g ω)) μ)
    (hf_sm : ∀ i, AEStronglyMeasurable (fun ω => f ω i) μ)
    (hg_sm : ∀ i, AEStronglyMeasurable (fun ω => g ω i) μ)
    (i : Fin n) :
    Integrable (fun ω => f ω i * g ω i) μ := by
  have hbound : ∀ᵐ ω ∂μ, ‖f ω i * g ω i‖ ≤ (e2 (f ω) + e2 (g ω)) / 2 := by
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := sq_le_e2 (f ω) i
    have h2 := sq_le_e2 (g ω) i
    have hnon1 : 0 ≤ |f ω i| := abs_nonneg _
    have hnon2 : 0 ≤ |g ω i| := abs_nonneg _
    have hprod : |f ω i| * |g ω i| ≤ ((f ω i) ^ 2 + (g ω i) ^ 2) / 2 := by
      have hsq : 0 ≤ (|f ω i| - |g ω i|) ^ 2 := sq_nonneg _
      have hf2 : |f ω i| ^ 2 = (f ω i) ^ 2 := sq_abs _
      have hg2 : |g ω i| ^ 2 = (g ω i) ^ 2 := sq_abs _
      nlinarith [hsq, hf2, hg2]
    nlinarith
  have hint : Integrable (fun ω => (e2 (f ω) + e2 (g ω)) / 2) μ := by
    have h := hf.add hg
    simpa [div_eq_mul_inv, mul_comm] using h.mul_const (1/2 : ℝ)
  exact Integrable.mono' hint ((hf_sm i).mul (hg_sm i)) hbound


lemma e2_le_two_sq_enorm_add {n : ℕ} {x z : Fin n → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hC0 : 0 ≤ C)
    (h : enorm x ≤ ρ * enorm z + C) :
    e2 x ≤ 2 * ρ ^ 2 * e2 z + 2 * C ^ 2 := by
  have hx : e2 x = enorm x ^ 2 := (enorm_sq x).symm
  have hz : e2 z = enorm z ^ 2 := (enorm_sq z).symm
  have hsq : enorm x ^ 2 ≤ (ρ * enorm z + C) ^ 2 :=
    pow_le_pow_left₀ (enorm_nonneg x) h 2
  have h2 : (ρ * enorm z + C) ^ 2 ≤ 2 * ρ ^ 2 * enorm z ^ 2 + 2 * C ^ 2 := by
    have h0 : 0 ≤ (ρ * enorm z - C) ^ 2 := sq_nonneg _
    nlinarith [h0]
  rw [hx, hz]
  linarith

lemma integrable_e2_of_enorm_bound {n : ℕ} {z x : Ω → Fin n → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hC0 : 0 ≤ C)
    (hz_int : Integrable (fun ω => e2 (z ω)) μ)
    (hx_sm : ∀ i, StronglyMeasurable[mΩ] (fun ω => x ω i))
    (hbound : ∀ᵐ ω ∂μ, enorm (x ω) ≤ ρ * enorm (z ω) + C) :
    Integrable (fun ω => e2 (x ω)) μ := by
  have hbound2 : ∀ᵐ ω ∂μ, ‖e2 (x ω)‖ ≤ 2 * ρ ^ 2 * e2 (z ω) + 2 * C ^ 2 := by
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (e2_nonneg (x ω))]
    exact e2_le_two_sq_enorm_add hρ0 hC0 hω
  have hint : Integrable (fun ω => 2 * ρ ^ 2 * e2 (z ω) + 2 * C ^ 2) μ := by
    have h1 : Integrable (fun ω => 2 * ρ ^ 2 * e2 (z ω)) μ :=
      hz_int.const_mul (2 * ρ ^ 2)
    have h2 : Integrable (fun _ : Ω => 2 * C ^ 2) μ := integrable_const _
    refine (h1.add h2).congr ?_
    filter_upwards with ω
    simp
  exact Integrable.mono' hint (stronglyMeasurable_e2 hx_sm).aestronglyMeasurable hbound2


lemma condExp_dot_eq_zero {n : ℕ} (a b : Ω → Fin n → ℝ) (m : MeasurableSpace Ω)
    (ha : ∀ i, StronglyMeasurable[m] (fun ω => a ω i))
    (hb : ∀ i, Integrable (fun ω => b ω i) μ)
    (hprod : ∀ i, Integrable (fun ω => a ω i * b ω i) μ)
    (hbmean : ∀ i, μ[fun ω => b ω i | m] =ᵐ[μ] 0) :
    μ[fun ω => (a ω) ⬝ᵥ (b ω) | m] =ᵐ[μ] 0 := by
  have hdot : (fun ω : Ω => (a ω) ⬝ᵥ (b ω)) = fun ω => ∑ i, a ω i * b ω i := by
    funext ω; rfl
  have hpi : (fun ω : Ω => ∑ i, a ω i * b ω i) = ∑ i : Fin n, (fun ω => a ω i * b ω i) := by
    funext ω; simp [Finset.sum_apply]
  rw [hdot, hpi]
  have hfam : ∀ i : Fin n, μ[fun ω => a ω i * b ω i | m] =ᵐ[μ] 0 := by
    intro i
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := m)
      (f := fun ω => a ω i) (g := fun ω => b ω i) (ha i) (hprod i) (hb i)
    refine hpull.trans ?_
    filter_upwards [hbmean i] with ω hω
    simp [hω]
  have hsum := MeasureTheory.condExp_finsetSum (μ := μ)
    (s := Finset.univ) (f := fun i ω => a ω i * b ω i)
    (fun i _ => hprod i) m
  refine hsum.trans ?_
  have hzero_sum : (fun ω => ∑ i : Fin n, μ[fun ω => a ω i * b ω i | m] ω) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.2 hfam] with ω hω
    simp [hω]
  have hsumfun : (∑ i : Fin n, μ[fun ω => a ω i * b ω i | m]) =
      fun ω => ∑ i : Fin n, μ[fun ω => a ω i * b ω i | m] ω := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hsumfun]
  exact hzero_sum



lemma condExp_e2_add_le {n : ℕ} {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ)
    {z zA zN : Ω → Fin n → ℝ} {σ2 : ℝ}
    (hz_eq : ∀ ω, z ω = zA ω + zN ω)
    (hA_sm : StronglyMeasurable[m] (fun ω => e2 (zA ω)))
    (hA_int : Integrable (fun ω => e2 (zA ω)) μ)
    (hN_int : Integrable (fun ω => e2 (zN ω)) μ)
    (hcross_int : Integrable (fun ω => (zA ω) ⬝ᵥ (zN ω)) μ)
    (hcross_zero : μ[fun ω => (zA ω) ⬝ᵥ (zN ω) | m] =ᵐ[μ] 0)
    (hnoise : μ[fun ω => e2 (zN ω) | m] ≤ᵐ[μ] fun _ => σ2) :
    μ[fun ω => e2 (z ω) | m] ≤ᵐ[μ] fun ω => e2 (zA ω) + σ2 := by
  let fA : Ω → ℝ := fun ω => e2 (zA ω)
  let gcr : Ω → ℝ := fun ω => (zA ω) ⬝ᵥ (zN ω)
  let fc : Ω → ℝ := fun ω => (2 : ℝ) * gcr ω
  let fN : Ω → ℝ := fun ω => e2 (zN ω)
  have hfc_int : Integrable fc μ := by
    have := hcross_int.const_mul (2 : ℝ)
    simpa [fc, gcr, mul_comm] using this
  have hA_fc_int : Integrable (fA + fc) μ := hA_int.add hfc_int
  have hsum_int : Integrable (fA + fc + fN) μ := hA_fc_int.add hN_int
  have hz_fun : (fun ω => e2 (z ω)) = fA + fc + fN := by
    funext ω
    simp only [fA, fc, fN, gcr, Pi.add_apply, hz_eq ω]
    rw [e2_add_eq]
  have heq0 : μ[fun ω => e2 (z ω) | m] =ᵐ[μ] μ[fA + fc + fN | m] := by
    rw [hz_fun]
  have hadd1 : μ[fA + fc + fN | m] =ᵐ[μ] μ[fA + fc | m] + μ[fN | m] := by
    exact MeasureTheory.condExp_add (μ := μ) (f := fA + fc) (g := fN) hA_fc_int hN_int m
  have hadd2 : μ[fA + fc | m] =ᵐ[μ] μ[fA | m] + μ[fc | m] := by
    exact MeasureTheory.condExp_add (μ := μ) (f := fA) (g := fc) hA_int hfc_int m
  have hAeq : μ[fA | m] = fA := by
    exact MeasureTheory.condExp_of_stronglyMeasurable (μ := μ) hm hA_sm hA_int
  have hAeq_ae : μ[fA | m] =ᵐ[μ] fA := Filter.EventuallyEq.of_eq hAeq
  have hcross_zero' : μ[gcr | m] =ᵐ[μ] 0 := by
    simpa [gcr] using hcross_zero
  have hfceq : fc = (2 : ℝ) • gcr := by
    funext ω; simp [fc]
  have hfczero : μ[fc | m] =ᵐ[μ] 0 := by
    have hsm := MeasureTheory.condExp_smul (μ := μ) (𝕜 := ℝ) (c := (2 : ℝ)) gcr m
    have h1 : μ[fc | m] =ᵐ[μ] (2 : ℝ) • μ[gcr | m] := by
      rw [hfceq]
      exact hsm
    refine h1.trans ?_
    filter_upwards [hcross_zero'] with ω hω
    simp [hω]
  have hnoise' : μ[fN | m] ≤ᵐ[μ] fun _ => σ2 := hnoise
  have hchain : μ[fun ω => e2 (z ω) | m] =ᵐ[μ]
      fun ω => fA ω + μ[fc | m] ω + μ[fN | m] ω := by
    refine heq0.trans (hadd1.trans ?_)
    have hmid : μ[fA + fc | m] + μ[fN | m] =ᵐ[μ]
        (μ[fA | m] + μ[fc | m]) + μ[fN | m] :=
      hadd2.add (Filter.EventuallyEq.rfl)
    refine hmid.trans ?_
    filter_upwards [hAeq_ae] with ω hAω
    simp only [Pi.add_apply, hAω]
  have hfinal : ∀ᵐ ω ∂μ,
      μ[fun ω => e2 (z ω) | m] ω ≤ (fun ω => e2 (zA ω) + σ2) ω := by
    filter_upwards [hchain, hfczero, hnoise'] with ω hEq hfcω hNω
    rw [hEq]
    simp only [fA]
    have hN : μ[fN | m] ω ≤ σ2 := hNω
    simp [hfcω]
    linarith
  exact hfinal



end Prob

lemma geom_unroll {u : ℕ → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hrec : ∀ t, u (t + 1) ≤ ρ * u t + C) :
    ∀ t, u t ≤ ρ ^ t * u 0 + C * (1 - ρ ^ t) / (1 - ρ) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : u (t + 1) ≤ ρ * (ρ ^ t * u 0 + C * (1 - ρ ^ t) / (1 - ρ)) + C := by
      have h1 : ρ * u t ≤ ρ * (ρ ^ t * u 0 + C * (1 - ρ ^ t) / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left ih hρ0
      linarith [hrec t]
    have hne : 1 - ρ ≠ 0 := by linarith
    have heq : ρ * (ρ ^ t * u 0 + C * (1 - ρ ^ t) / (1 - ρ)) + C =
        ρ ^ (t + 1) * u 0 + C * (1 - ρ ^ (t + 1)) / (1 - ρ) := by
      rw [pow_succ]
      field_simp [hne]
      ring
    linarith [hstep, heq]

lemma geom_unroll_bound {u : ℕ → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hrec : ∀ t, u (t + 1) ≤ ρ * u t + C) (t : ℕ) :
    u t ≤ ρ ^ t * u 0 + C / (1 - ρ) := by
  have h := geom_unroll hρ0 hρ1 hC hrec t
  have h1 : 0 < 1 - ρ := by linarith
  have hpow : 0 ≤ 1 - ρ ^ t := by
    have : ρ ^ t ≤ 1 := pow_le_one₀ hρ0 (le_of_lt hρ1)
    linarith
  have hfrac : C * (1 - ρ ^ t) / (1 - ρ) ≤ C / (1 - ρ) := by
    have hpow_nonneg : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
    have h2 : (1 - ρ ^ t) / (1 - ρ) ≤ 1 / (1 - ρ) := by
      apply div_le_div_of_nonneg_right _ h1.le
      linarith
    have := mul_le_mul_of_nonneg_left h2 hC
    simpa [div_eq_mul_inv, mul_assoc] using this
  linarith



section StochasticContraction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integrable_coord_of_e2 {n : ℕ} {f : Ω → Fin n → ℝ}
    (hf : Integrable (fun ω => e2 (f ω)) μ)
    (hsm : ∀ i, AEStronglyMeasurable (fun ω => f ω i) μ) (i : Fin n) :
    Integrable (fun ω => f ω i) μ := by
  have hbound : ∀ᵐ ω ∂μ, ‖f ω i‖ ≤ 1 + e2 (f ω) := by
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have hsq := sq_le_e2 (f ω) i
    have hsq_abs : (f ω i) ^ 2 = |f ω i| ^ 2 := (sq_abs (f ω i)).symm
    have hnon : 0 ≤ |f ω i| := abs_nonneg _
    have hsq' : 0 ≤ (|f ω i| - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hint : Integrable (fun ω => 1 + e2 (f ω)) μ := by
    have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    have h := h1.add hf
    refine h.congr ?_
    filter_upwards with ω
    simp
  exact Integrable.mono' hint (hsm i) hbound

lemma integrable_dot_of_e2 {n : ℕ} {f g : Ω → Fin n → ℝ}
    (hf : Integrable (fun ω => e2 (f ω)) μ)
    (hg : Integrable (fun ω => e2 (g ω)) μ)
    (hf_sm : ∀ i, AEStronglyMeasurable (fun ω => f ω i) μ)
    (hg_sm : ∀ i, AEStronglyMeasurable (fun ω => g ω i) μ) :
    Integrable (fun ω => (f ω) ⬝ᵥ (g ω)) μ := by
  have hcoord : ∀ i : Fin n, Integrable (fun ω => f ω i * g ω i) μ :=
    fun i => integrable_coord_mul_of_e2 hf hg hf_sm hg_sm i
  have hsum_int : Integrable (fun ω => ∑ i, f ω i * g ω i) μ := by
    have h := integrable_finsetSum (s := Finset.univ) (f := fun i ω => f ω i * g ω i)
      (μ := μ) (fun i _ => hcoord i)
    simpa only [Finset.sum_apply] using h
  simpa [dotProduct] using hsum_int

lemma enorm_whitened_step_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : ℝ} (hη0 : 0 < η)
    (hηle : η * lambdamax A ≤ 1) {γmax : ℝ} (hγmax : 0 ≤ γmax)
    {z s : Fin n → ℝ} {γ : ℝ} (hγ : |γ| ≤ γmax) (hs : enorm s ≤ 1) :
    enorm (Mmat η A *ᵥ z + (η * γ) • s) ≤
      (1 - η * lambda1 A) * enorm z + η * γmax := by
  have h1 := enorm_add_le (Mmat η A *ᵥ z) ((η * γ) • s)
  have h2 := enorm_Mmat_le hA hη0 hηle z
  have h3 : enorm ((η * γ) • s) = |η * γ| * enorm s := enorm_smul (η * γ) s
  have hηabs : |η * γ| = η * |γ| := by rw [abs_mul, abs_of_pos hη0]
  have h4 : |η * γ| * enorm s ≤ η * γmax := by
    rw [hηabs]
    have hγnon : 0 ≤ |γ| := abs_nonneg γ
    have h1' : η * |γ| * enorm s ≤ η * γmax * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hγ hη0.le
      · exact hs
      · exact enorm_nonneg s
      · exact mul_nonneg hη0.le hγmax
    nlinarith
  linarith

lemma e2_step_rho_zero {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : ℝ} (hη0 : 0 < η)
    (hηle : η * lambdamax A ≤ 1) (hlam : 0 < lambda1 A)
    (hρ : 1 - η * lambda1 A = 0) {γmax : ℝ} (hγmax : 0 ≤ γmax)
    {z s : Fin n → ℝ} {γ : ℝ} (hγ : |γ| ≤ γmax) (hs : enorm s ≤ 1) :
    e2 (Mmat η A *ᵥ z + (η * γ) • s) ≤ η ^ 2 * γmax ^ 2 := by
  have hM0 : Mmat η A = 0 :=
    (rho_eq_zero_iff_Mmat_zero hA hη0 hηle hlam).mp hρ
  rw [hM0, Matrix.zero_mulVec, zero_add]
  rw [e2_smul]
  have hsq_s : e2 s = enorm s ^ 2 := (enorm_sq s).symm
  have hs2 : e2 s ≤ 1 := by
    rw [hsq_s]
    nlinarith [enorm_nonneg s]
  have hγη : |η * γ| ≤ η * γmax := by
    rw [abs_mul, abs_of_pos hη0]
    exact mul_le_mul_of_nonneg_left hγ hη0.le
  have hγη_non : 0 ≤ |η * γ| := abs_nonneg _
  have hsq : (η * γ) ^ 2 ≤ (η * γmax) ^ 2 := by
    have h1 : |η * γ| ^ 2 = (η * γ) ^ 2 := sq_abs _
    have h2 : (η * γmax) ^ 2 = (η * γmax) ^ 2 := rfl
    nlinarith [hγη, sq_nonneg (η * γmax), sq_abs (η * γ)]
  have hnon : 0 ≤ (η * γ) ^ 2 := sq_nonneg _
  nlinarith


lemma stronglyMeasurable_coord_sub_const {n : ℕ} {m' : MeasurableSpace Ω}
    {f : Ω → Fin n → ℝ} (hf : ∀ i, StronglyMeasurable[m'] (fun ω => f ω i))
    (v : Fin n → ℝ) (i : Fin n) :
    StronglyMeasurable[m'] (fun ω => (f ω - v) i) := by
  have hconst : StronglyMeasurable[m'] (fun _ : Ω => v i) := stronglyMeasurable_const
  have hsub : StronglyMeasurable[m'] (fun ω => f ω i - v i) := (hf i).sub hconst
  simpa [Pi.sub_apply] using hsub

lemma normD_sq_eq_e2_matSqrt {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (x : Fin n → ℝ) :
    normD D x ^ 2 = e2 (matSqrt D *ᵥ x) := by
  rw [normD_sq hD, ← e2_matSqrt_mulVec hD]

lemma condExp_mulVec_coord_eq_zero {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {f : Ω → Fin m → ℝ} {m' : MeasurableSpace Ω}
    (hf_int : ∀ j, Integrable (fun ω => f ω j) μ)
    (hf_mean : ∀ j, μ[fun ω => f ω j | m'] =ᵐ[μ] 0) (i : Fin n) :
    μ[fun ω => (A *ᵥ f ω) i | m'] =ᵐ[μ] 0 := by
  let g : Fin m → Ω → ℝ := fun j ω => A i j * f ω j
  have hg_int : ∀ j, Integrable (g j) μ := by
    intro j
    simpa [g] using (hf_int j).const_mul (A i j)
  have hg_mean : ∀ j, μ[g j | m'] =ᵐ[μ] 0 := by
    intro j
    have hsm := MeasureTheory.condExp_smul (μ := μ) (𝕜 := ℝ) (c := A i j)
      (f := fun ω => f ω j) m'
    have heq : g j = (A i j) • (fun ω => f ω j) := by
      funext ω
      simp [g]
    have h1 : μ[g j | m'] =ᵐ[μ] (A i j) • μ[fun ω => f ω j | m'] := by
      rw [heq]
      exact hsm
    refine h1.trans ?_
    filter_upwards [hf_mean j] with ω hω
    simp [hω]
  have hsum := MeasureTheory.condExp_finsetSum (μ := μ) (s := Finset.univ) (f := g)
    (fun j _ => hg_int j) m'
  have hfun : (fun ω => (A *ᵥ f ω) i) = ∑ j : Fin m, g j := by
    funext ω
    simp [Matrix.mulVec, dotProduct, g, Finset.sum_apply]
  rw [hfun]
  refine hsum.trans ?_
  have hzero : (fun ω => ∑ j : Fin m, μ[g j | m'] ω) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.2 hg_mean] with ω hω
    simp [hω]
  have hsumfun : (∑ j : Fin m, μ[g j | m']) =
      fun ω => ∑ j : Fin m, μ[g j | m'] ω := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hsumfun]
  exact hzero

lemma integrable_primal_coord_of_whitened {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) {f : Ω → Fin n → ℝ}
    (hf : Integrable (fun ω => e2 (matSqrt D *ᵥ f ω)) μ)
    (hf_sm : ∀ i, AEStronglyMeasurable (fun ω => (matSqrt D *ᵥ f ω) i) μ)
    (i : Fin n) :
    Integrable (fun ω => f ω i) μ := by
  have hw : ∀ j, Integrable (fun ω => (matSqrt D *ᵥ f ω) j) μ :=
    fun j => integrable_coord_of_e2 hf hf_sm j
  have hsum : Integrable
      (fun ω => ∑ j, (matInvSqrt D) i j * (matSqrt D *ᵥ f ω) j) μ := by
    have h := integrable_finsetSum (s := Finset.univ)
      (f := fun j ω => (matInvSqrt D) i j * (matSqrt D *ᵥ f ω) j)
      (μ := μ) (fun j _ => (hw j).const_mul ((matInvSqrt D) i j))
    simpa only [Finset.sum_apply] using h
  have heq : (fun ω => f ω i) =
      fun ω => ∑ j, (matInvSqrt D) i j * (matSqrt D *ᵥ f ω) j := by
    funext ω
    have hcomp : matInvSqrt D *ᵥ (matSqrt D *ᵥ f ω) = f ω := by
      rw [Matrix.mulVec_mulVec, matInvSqrt_mul_matSqrt D hD, Matrix.one_mulVec]
    calc f ω i = (matInvSqrt D *ᵥ (matSqrt D *ᵥ f ω)) i := by rw [hcomp]
      _ = ∑ j, (matInvSqrt D) i j * (matSqrt D *ᵥ f ω) j := by
          simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact hsum


end StochasticContraction


/-- Repaired stochastic contraction theorem (Theorem II.4.1 in whitened coordinates).

The process `z` satisfies the whitened error recursion
`z_{t+1} = M_η z_t + η γ_t s_t + ξ_t`.
The noise has zero conditional mean and conditional second moment bounded by `σξ²`,
and the current controls satisfy `|γ_t| ≤ γmax`, `‖s_t‖ ≤ 1`. Then

`E ‖z_t‖² ≤ (1 - η λ₁)^t E ‖z_0‖² + γmax² / λ₁² + σξ² / (η λ₁)`.
-/
theorem pinned_contraction_whitened
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ)
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {η : ℝ} (hη0 : 0 < η) (hηle : η * lambdamax A ≤ 1)
    (hlam : 0 < lambda1 A)
    {γmax σξ : ℝ} (hγmax : 0 ≤ γmax) (hσξ0 : 0 ≤ σξ)
    {z s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, z (t + 1) ω =
      Mmat η A *ᵥ z t ω + (η * γ t ω) • s t ω + ξ t ω)
    (hz_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => z t ω i))
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ, |γ t ω| ≤ γmax ∧ enorm (s t ω) ≤ 1)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => e2 (ξ t ω) | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hz2_int : ∀ t, Integrable (fun ω => e2 (z t ω)) μ)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (ξ t ω)) μ) :
    ∀ t, ∫ ω, e2 (z t ω) ∂μ ≤
      (1 - η * lambda1 A) ^ t * (∫ ω, e2 (z 0 ω) ∂μ) +
        γmax ^ 2 / (lambda1 A) ^ 2 + σξ ^ 2 / (η * lambda1 A) := by
  classical
  let ρ : ℝ := 1 - η * lambda1 A
  let C : ℝ := η ^ 2 * γmax ^ 2 / (1 - ρ) + σξ ^ 2
  have hρ0 : 0 ≤ ρ := by
    have hle : lambda1 A ≤ lambdamax A := lambda1_le_lambdamax hA
    have hmul : η * lambda1 A ≤ η * lambdamax A :=
      mul_le_mul_of_nonneg_left hle hη0.le
    have hηle2 : η * lambda1 A ≤ 1 := hmul.trans hηle
    dsimp [ρ]
    linarith
  have hρ1 : ρ < 1 := by
    have hpos : 0 < η * lambda1 A := mul_pos hη0 hlam
    dsimp [ρ]
    linarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ η ^ 2 * γmax ^ 2 / (1 - ρ) := by positivity
    positivity
  have hAt_coord_sm : ∀ (t : ℕ) (i : Fin n),
      StronglyMeasurable[F t]
        (fun ω => (Mmat η A *ᵥ z t ω + (η * γ t ω) • s t ω) i) := by
    intro t i
    have hM : StronglyMeasurable[F t] (fun ω => (Mmat η A *ᵥ z t ω) i) :=
      stronglyMeasurable_coord_mulVec (m' := F t) (A := Mmat η A) (f := z t) (hz_sm t) i
    have hγη : StronglyMeasurable[F t] (fun ω => η * γ t ω) := by
      have hconst : StronglyMeasurable[F t] (fun _ : Ω => η) := stronglyMeasurable_const
      exact hconst.mul (hγ_sm t)
    have hS : StronglyMeasurable[F t] (fun ω => (η * γ t ω) * s t ω i) :=
      hγη.mul (hs_sm t i)
    have hsum : StronglyMeasurable[F t]
        (fun ω => (Mmat η A *ᵥ z t ω) i + (η * γ t ω) * s t ω i) := hM.add hS
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum
  have h_step : ∀ t : ℕ,
      μ[fun ω => e2 (z (t + 1) ω) | F t] ≤ᵐ[μ]
        fun ω => ρ * e2 (z t ω) + C := by
    intro t
    let At : Ω → Fin n → ℝ :=
      fun ω => Mmat η A *ᵥ z t ω + (η * γ t ω) • s t ω
    have hAt_coord : ∀ i, StronglyMeasurable[F t] (fun ω => At ω i) := by
      intro i
      simpa [At] using hAt_coord_sm t i
    have hAt_e2_sm : StronglyMeasurable[F t] (fun ω => e2 (At ω)) :=
      stronglyMeasurable_e2 hAt_coord
    have hAt_coord_amb : ∀ i, StronglyMeasurable[mΩ] (fun ω => At ω i) :=
      fun i => (hAt_coord i).mono (F.le t)
    have hAt_coord_ae : ∀ i, AEStronglyMeasurable (fun ω => At ω i) μ :=
      fun i => (hAt_coord_amb i).aestronglyMeasurable
    have hAt_bound : ∀ᵐ ω ∂μ, enorm (At ω) ≤ ρ * enorm (z t ω) + η * γmax := by
      filter_upwards [hctrl t] with ω hω
      have h := enorm_whitened_step_le (A := A) (hA := hA) (η := η)
        (hη0 := hη0) (hηle := hηle) (γmax := γmax) (hγmax := hγmax)
        (z := z t ω) (s := s t ω) (γ := γ t ω) (hγ := hω.1) (hs := hω.2)
      simpa [At, ρ] using h
    have hAt2_int : Integrable (fun ω => e2 (At ω)) μ :=
      integrable_e2_of_enorm_bound hρ0 (mul_nonneg hη0.le hγmax)
        (hz2_int t) hAt_coord_amb hAt_bound
    have hξ_coord_amb : ∀ i, StronglyMeasurable[mΩ] (fun ω => ξ t ω i) :=
      fun i => (hξ_sm t i).mono (F.le (t + 1))
    have hξ_coord_ae : ∀ i, AEStronglyMeasurable (fun ω => ξ t ω i) μ :=
      fun i => (hξ_coord_amb i).aestronglyMeasurable
    have hξ_coord_int : ∀ i, Integrable (fun ω => ξ t ω i) μ :=
      fun i => integrable_coord_of_e2 (hξ2_int t) hξ_coord_ae i
    have hprod_int : ∀ i, Integrable (fun ω => At ω i * ξ t ω i) μ :=
      fun i => integrable_coord_mul_of_e2 hAt2_int (hξ2_int t)
        hAt_coord_ae hξ_coord_ae i
    have hdot_int : Integrable (fun ω => (At ω) ⬝ᵥ (ξ t ω)) μ :=
      integrable_dot_of_e2 hAt2_int (hξ2_int t) hAt_coord_ae hξ_coord_ae
    have hdot_zero : μ[fun ω => (At ω) ⬝ᵥ (ξ t ω) | F t] =ᵐ[μ] 0 :=
      condExp_dot_eq_zero (μ := μ) (a := At) (b := ξ t) (m := F t)
        hAt_coord hξ_coord_int hprod_int (hξ_mean t)
    have hstep0 : μ[fun ω => e2 (z (t + 1) ω) | F t] ≤ᵐ[μ]
        fun ω => e2 (At ω) + σξ ^ 2 := by
      have hz_eq : ∀ ω, z (t + 1) ω = At ω + ξ t ω := by
        intro ω
        rw [hrec t ω]
      exact condExp_e2_add_le (μ := μ) (m := F t) (hm := F.le t)
        (z := z (t + 1)) (zA := At) (zN := ξ t) (σ2 := σξ ^ 2)
        hz_eq hAt_e2_sm hAt2_int (hξ2_int t) hdot_int hdot_zero (hξ_mom t)
    have hAbound : ∀ᵐ ω ∂μ,
        e2 (At ω) ≤ ρ * e2 (z t ω) + η ^ 2 * γmax ^ 2 / (1 - ρ) := by
      by_cases hρpos : 0 < ρ
      · filter_upwards [hctrl t] with ω hω
        have h := e2_M_add_smul_le hA hη0 hηle hlam (ρ := ρ) rfl hρpos
          hγmax (z := z t ω) (s := s t ω) (γ := γ t ω) hω.1 hω.2
        simpa [At, ρ] using h
      · have hρzero : ρ = 0 := le_antisymm (le_of_not_gt hρpos) hρ0
        have hρeq : 1 - η * lambda1 A = 0 := by
          dsimp [ρ] at hρzero ⊢
          linarith
        filter_upwards [hctrl t] with ω hω
        have h := e2_step_rho_zero (A := A) (η := η) hA hη0 hηle hlam hρeq
          hγmax (z := z t ω) (s := s t ω) (γ := γ t ω) hω.1 hω.2
        simpa [At, hρzero] using h
    refine hstep0.trans ?_
    filter_upwards [hAbound] with ω hω
    dsimp [C]
    linarith
  have h_int_step : ∀ t : ℕ,
      (∫ ω, e2 (z (t + 1) ω) ∂μ) ≤ ρ * (∫ ω, e2 (z t ω) ∂μ) + C := by
    intro t
    have hcond_eq : (∫ ω, e2 (z (t + 1) ω) ∂μ) =
        ∫ ω, (μ[fun ω => e2 (z (t + 1) ω) | F t]) ω ∂μ := by
      exact (integral_condExp (μ := μ) (m := F t)
        (f := fun ω => e2 (z (t + 1) ω)) (F.le t)).symm
    have hrhs_int : Integrable (fun ω => ρ * e2 (z t ω) + C) μ := by
      have h1 : Integrable (fun ω => ρ * e2 (z t ω)) μ :=
        (hz2_int t).const_mul ρ
      have h2 : Integrable (fun _ : Ω => C) μ := integrable_const _
      refine (h1.add h2).congr ?_
      filter_upwards with ω
      simp
    have hmono : (∫ ω, (μ[fun ω => e2 (z (t + 1) ω) | F t]) ω ∂μ) ≤
        ∫ ω, (ρ * e2 (z t ω) + C) ∂μ :=
      integral_mono_ae integrable_condExp hrhs_int (h_step t)
    have hrhs_eval : (∫ ω, (ρ * e2 (z t ω) + C) ∂μ) =
        ρ * (∫ ω, e2 (z t ω) ∂μ) + C := by
      have h1 : Integrable (fun ω => ρ * e2 (z t ω)) μ :=
        (hz2_int t).const_mul ρ
      have h2 : Integrable (fun _ : Ω => C) μ := integrable_const _
      have heval : (∫ ω, (ρ * e2 (z t ω) + C) ∂μ) =
          (∫ ω, ρ * e2 (z t ω) ∂μ) + ∫ ω, C ∂μ := by
        have := integral_add h1 h2
        -- `fun ω => ρ * e2 (z t ω) + C` is function addition
        convert this using 1
      rw [heval]
      have hcm : (∫ ω, ρ * e2 (z t ω) ∂μ) = ρ * (∫ ω, e2 (z t ω) ∂μ) := by
        have := integral_const_mul (μ := μ) ρ (fun ω => e2 (z t ω))
        simpa [mul_comm] using this
      rw [hcm]
      have hconst : (∫ _ : Ω, C ∂μ) = C := by
        rw [integral_const]
        simp [Measure.real]
      rw [hconst]
    rw [hcond_eq]
    linarith
  have hbound := fun t => geom_unroll_bound (u := fun t => ∫ ω, e2 (z t ω) ∂μ)
    hρ0 hρ1 hC0 h_int_step t
  have hconst_eq : C / (1 - ρ) = γmax ^ 2 / (lambda1 A) ^ 2 + σξ ^ 2 / (η * lambda1 A) := by
    have h1ρ : 1 - ρ = η * lambda1 A := by dsimp [ρ]; ring
    have hηne : η ≠ 0 := ne_of_gt hη0
    have hlam_ne : lambda1 A ≠ 0 := ne_of_gt hlam
    dsimp [C]
    rw [h1ρ]
    field_simp [hηne, hlam_ne]
  intro t
  have h := hbound t
  have h' : (∫ ω, e2 (z t ω) ∂μ) ≤
      ρ ^ t * (∫ ω, e2 (z 0 ω) ∂μ) +
        (γmax ^ 2 / (lambda1 A) ^ 2 + σξ ^ 2 / (η * lambda1 A)) := by
    rw [← hconst_eq]
    exact h
  simpa [ρ, add_assoc] using h'

/-- Repaired stochastic contraction theorem in primal variables (Proposition 2, Part 1). -/
theorem pinned_contraction
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ)
    {m n : ℕ} [NeZero n] {δ : Matrix (Fin m) (Fin n) ℝ}
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin m → ℝ) (hSig : Sig.PosDef) (hD : D.PosDef)
    (hlam : 0 < lambda1 (LbarMat δ Sig D))
    {η : ℝ} (hη0 : 0 < η)
    (hηle : η * lambdamax (LbarMat δ Sig D) ≤ 1)
    {γmax σξ : ℝ} (hγmax : 0 ≤ γmax) (hσξ0 : 0 ≤ σξ)
    {x s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
        η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
        (η * γ t ω) • s t ω + ξ t ω)
    (hx_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => x t ω i))
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ, |γ t ω| ≤ γmax ∧ normD D (s t ω) ≤ 1)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => normD D (ξ t ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hx2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ (x t ω - pinVec δ Sig c))) μ)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ) :
    ∀ t, ∫ ω, e2 (matSqrt D *ᵥ (x t ω - pinVec δ Sig c)) ∂μ ≤
      (1 - η * lambda1 (LbarMat δ Sig D)) ^ t *
          (∫ ω, e2 (matSqrt D *ᵥ (x 0 ω - pinVec δ Sig c)) ∂μ) +
        γmax ^ 2 / (lambda1 (LbarMat δ Sig D)) ^ 2 +
          σξ ^ 2 / (η * lambda1 (LbarMat δ Sig D)) := by
  classical
  let pin : Fin n → ℝ := pinVec δ Sig c
  let z : ℕ → Ω → Fin n → ℝ := fun t ω => matSqrt D *ᵥ (x t ω - pin)
  let st : ℕ → Ω → Fin n → ℝ := fun t ω => matSqrt D *ᵥ s t ω
  let xt : ℕ → Ω → Fin n → ℝ := fun t ω => matSqrt D *ᵥ ξ t ω
  have hrec_w : ∀ t ω, z (t + 1) ω =
      Mmat η (LbarMat δ Sig D) *ᵥ z t ω + (η * γ t ω) • st t ω + xt t ω := by
    intro t ω
    let xω : ℕ → Fin n → ℝ := fun u => x u ω
    let sω : ℕ → Fin n → ℝ := fun u => s u ω
    let ξω : ℕ → Fin n → ℝ := fun u => ξ u ω
    let γω : ℕ → ℝ := fun u => γ u ω
    have hrecω : ∀ u, xω (u + 1) = xω u -
        η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xω u - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
        (η * γω u) • sω u + ξω u := by
      intro u
      simpa [xω, sω, ξω, γω] using hrec u ω
    have h := whitened_recursion (η := η) δ c hSig hD hlam
      (x := xω) (s := sω) (ξ := ξω) (γ := γω) hrecω t
    simpa [xω, sω, ξω, γω, z, st, xt, pin] using h
  have hz_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => z t ω i) := by
    intro t i
    have hsub : ∀ j, StronglyMeasurable[F t] (fun ω => (x t ω - pin) j) := by
      intro j
      exact stronglyMeasurable_coord_sub_const (m' := F t) (f := x t) (hx_sm t) pin j
    exact stronglyMeasurable_coord_mulVec (m' := F t) (A := matSqrt D)
      (f := fun ω => x t ω - pin) hsub i
  have hst_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => st t ω i) := by
    intro t i
    exact stronglyMeasurable_coord_mulVec (m' := F t) (A := matSqrt D)
      (f := s t) (hs_sm t) i
  have hxt_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => xt t ω i) := by
    intro t i
    exact stronglyMeasurable_coord_mulVec (m' := F (t + 1)) (A := matSqrt D)
      (f := ξ t) (hξ_sm t) i
  have hctrl' : ∀ t, ∀ᵐ ω ∂μ, |γ t ω| ≤ γmax ∧ enorm (st t ω) ≤ 1 := by
    intro t
    filter_upwards [hctrl t] with ω hω
    refine ⟨hω.1, ?_⟩
    have hnorm : enorm (st t ω) = normD D (s t ω) := by
      simp [st, enorm_matSqrt_eq_normD hD]
    rw [hnorm]
    exact hω.2
  have hξ_coord_int : ∀ t i, Integrable (fun ω => ξ t ω i) μ := by
    intro t i
    have hw_sm : ∀ j, AEStronglyMeasurable
        (fun ω => (matSqrt D *ᵥ ξ t ω) j) μ := by
      intro j
      exact ((stronglyMeasurable_coord_mulVec (m' := F (t + 1))
        (A := matSqrt D) (f := ξ t) (hξ_sm t) j).mono (F.le (t + 1))).aestronglyMeasurable
    exact integrable_primal_coord_of_whitened (μ := μ) hD (hξ2_int t) hw_sm i
  have hxt_mean : ∀ t i, μ[fun ω => xt t ω i | F t] =ᵐ[μ] 0 := by
    intro t i
    have h := condExp_mulVec_coord_eq_zero (μ := μ) (A := matSqrt D)
      (f := ξ t) (m' := F t) (hξ_coord_int t) (hξ_mean t) i
    simpa [xt] using h
  have hxt_mom : ∀ t, μ[fun ω => e2 (xt t ω) | F t] ≤ᵐ[μ] fun _ => σξ ^ 2 := by
    intro t
    have hcongr : μ[fun ω => e2 (xt t ω) | F t] =ᵐ[μ]
        μ[fun ω => normD D (ξ t ω) ^ 2 | F t] := by
      apply MeasureTheory.condExp_congr_ae
      filter_upwards with ω
      have h := normD_sq_eq_e2_matSqrt hD (ξ t ω)
      simpa [xt] using h.symm
    exact (Filter.EventuallyEq.le hcongr).trans (hξ_mom t)
  have hmain := pinned_contraction_whitened (μ := μ) (mΩ := mΩ) F
    (A := LbarMat δ Sig D) (hA := LbarMat_isHermitian δ hSig hD)
    (η := η) hη0 hηle hlam hγmax hσξ0
    (z := z) (s := st) (ξ := xt) (γ := γ)
    hrec_w hz_sm hst_sm hγ_sm hctrl' hxt_sm hxt_mean hxt_mom hx2_int hξ2_int
  simpa [z, pin] using hmain

/-- Unscaled-jump variant in whitened coordinates: the jump enters as `γ_t s_t`
(no factor `η`), cf. (P1-H7) and (L'). -/
theorem pinned_contraction_whitened_unscaled
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ)
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {η : ℝ} (hη0 : 0 < η) (hηle : η * lambdamax A ≤ 1)
    (hlam : 0 < lambda1 A)
    {γmax σξ : ℝ} (hγmax : 0 ≤ γmax) (hσξ0 : 0 ≤ σξ)
    {z s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, z (t + 1) ω =
      Mmat η A *ᵥ z t ω + (γ t ω) • s t ω + ξ t ω)
    (hz_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => z t ω i))
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ, |γ t ω| ≤ γmax ∧ enorm (s t ω) ≤ 1)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => e2 (ξ t ω) | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hz2_int : ∀ t, Integrable (fun ω => e2 (z t ω)) μ)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (ξ t ω)) μ) :
    ∀ t, ∫ ω, e2 (z t ω) ∂μ ≤
      (1 - η * lambda1 A) ^ t * (∫ ω, e2 (z 0 ω) ∂μ) +
        γmax ^ 2 / (η ^ 2 * (lambda1 A) ^ 2) +
          σξ ^ 2 / (η * lambda1 A) := by
  classical
  let γ' : ℕ → Ω → ℝ := fun t ω => γ t ω / η
  let γmax' : ℝ := γmax / η
  have hγmax' : 0 ≤ γmax' := div_nonneg hγmax hη0.le
  have hγ'_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ' t ω) := by
    intro t
    have hinv : StronglyMeasurable[F t] (fun _ : Ω => η⁻¹) := stronglyMeasurable_const
    have h : StronglyMeasurable[F t] (fun ω => γ t ω * η⁻¹) := (hγ_sm t).mul hinv
    simpa [γ', div_eq_mul_inv] using h
  have hrec' : ∀ t ω, z (t + 1) ω =
      Mmat η A *ᵥ z t ω + (η * γ' t ω) • s t ω + ξ t ω := by
    intro t ω
    have hcoef : η * γ' t ω = γ t ω := by
      simp [γ']
      field_simp
    rw [hcoef]
    exact hrec t ω
  have hctrl' : ∀ t, ∀ᵐ ω ∂μ, |γ' t ω| ≤ γmax' ∧ enorm (s t ω) ≤ 1 := by
    intro t
    filter_upwards [hctrl t] with ω hω
    refine ⟨?_, hω.2⟩
    simp only [γ', γmax', abs_div, abs_of_pos hη0]
    exact div_le_div_of_nonneg_right hω.1 hη0.le
  have h := pinned_contraction_whitened (μ := μ) (mΩ := mΩ) F
    (A := A) (hA := hA) (η := η) hη0 hηle hlam (γmax := γmax') hγmax'
    hσξ0 (z := z) (s := s) (ξ := ξ) (γ := γ')
    hrec' hz_sm hs_sm hγ'_sm hctrl' hξ_sm hξ_mean hξ_mom hz2_int hξ2_int
  intro t
  have hconst : γmax' ^ 2 / (lambda1 A) ^ 2 =
      γmax ^ 2 / (η ^ 2 * (lambda1 A) ^ 2) := by
    simp only [γmax']
    rw [div_pow]
    field_simp
  have ht := h t
  rw [hconst] at ht
  exact ht

/-- Unscaled-jump variant in primal variables. -/
theorem pinned_contraction_unscaled
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ)
    {m n : ℕ} [NeZero n] {δ : Matrix (Fin m) (Fin n) ℝ}
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin m → ℝ) (hSig : Sig.PosDef) (hD : D.PosDef)
    (hlam : 0 < lambda1 (LbarMat δ Sig D))
    {η : ℝ} (hη0 : 0 < η)
    (hηle : η * lambdamax (LbarMat δ Sig D) ≤ 1)
    {γmax σξ : ℝ} (hγmax : 0 ≤ γmax) (hσξ0 : 0 ≤ σξ)
    {x s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
        η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
        (γ t ω) • s t ω + ξ t ω)
    (hx_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => x t ω i))
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ, |γ t ω| ≤ γmax ∧ normD D (s t ω) ≤ 1)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => normD D (ξ t ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hx2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ (x t ω - pinVec δ Sig c))) μ)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ) :
    ∀ t, ∫ ω, e2 (matSqrt D *ᵥ (x t ω - pinVec δ Sig c)) ∂μ ≤
      (1 - η * lambda1 (LbarMat δ Sig D)) ^ t *
          (∫ ω, e2 (matSqrt D *ᵥ (x 0 ω - pinVec δ Sig c)) ∂μ) +
        γmax ^ 2 / (η ^ 2 * (lambda1 (LbarMat δ Sig D)) ^ 2) +
          σξ ^ 2 / (η * lambda1 (LbarMat δ Sig D)) := by
  classical
  let γ' : ℕ → Ω → ℝ := fun t ω => γ t ω / η
  let γmax' : ℝ := γmax / η
  have hγmax' : 0 ≤ γmax' := div_nonneg hγmax hη0.le
  have hγ'_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ' t ω) := by
    intro t
    have hinv : StronglyMeasurable[F t] (fun _ : Ω => η⁻¹) := stronglyMeasurable_const
    have h : StronglyMeasurable[F t] (fun ω => γ t ω * η⁻¹) := (hγ_sm t).mul hinv
    simpa [γ', div_eq_mul_inv] using h
  have hrec' : ∀ t ω, x (t + 1) ω = x t ω -
        η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
        (η * γ' t ω) • s t ω + ξ t ω := by
    intro t ω
    have hcoef : η * γ' t ω = γ t ω := by
      simp [γ']
      field_simp
    rw [hcoef]
    exact hrec t ω
  have hctrl' : ∀ t, ∀ᵐ ω ∂μ, |γ' t ω| ≤ γmax' ∧ normD D (s t ω) ≤ 1 := by
    intro t
    filter_upwards [hctrl t] with ω hω
    refine ⟨?_, hω.2⟩
    simp only [γ', γmax', abs_div, abs_of_pos hη0]
    exact div_le_div_of_nonneg_right hω.1 hη0.le
  have h := pinned_contraction (μ := μ) (mΩ := mΩ) F
    (δ := δ) (Sig := Sig) (D := D) (c := c) hSig hD hlam
    (η := η) hη0 hηle (γmax := γmax') hγmax' hσξ0
    (x := x) (s := s) (ξ := ξ) (γ := γ')
    hrec' hx_sm hs_sm hγ'_sm hctrl' hξ_sm hξ_mean hξ_mom hx2_int hξ2_int
  intro t
  have hconst : γmax' ^ 2 / (lambda1 (LbarMat δ Sig D)) ^ 2 =
      γmax ^ 2 / (η ^ 2 * (lambda1 (LbarMat δ Sig D)) ^ 2) := by
    simp only [γmax']
    rw [div_pow]
    field_simp
  have ht := h t
  rw [hconst] at ht
  exact ht

/-! ## Small spectral computations used by the counterexamples and witnesses -/

lemma quad_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {lam : ℝ}
    (hx : A *ᵥ x = lam • x) : x ⬝ᵥ (A *ᵥ x) = lam * e2 x := by
  rw [hx]
  simp only [e2, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma lambda1_lambdamax_eq_of_quadratic {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {c C : ℝ}
    (hlower : ∀ x, c * e2 x ≤ x ⬝ᵥ (A *ᵥ x))
    (hupper : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ C * e2 x)
    (hmin : ∃ u, e2 u ≠ 0 ∧ u ⬝ᵥ (A *ᵥ u) = c * e2 u)
    (hmax : ∃ v, e2 v ≠ 0 ∧ v ⬝ᵥ (A *ᵥ v) = C * e2 v) :
    lambda1 A = c ∧ lambdamax A = C := by
  constructor
  · obtain ⟨u, hu2ne, huq⟩ := hmin
    have hu2pos : 0 < e2 u := lt_of_le_of_ne (e2_nonneg u) (Ne.symm hu2ne)
    have hle : lambda1 A ≤ c := by
      have h := rayleigh_lower hA u
      rw [huq] at h
      by_contra hnot
      have h' : (lambda1 A - c) * e2 u ≤ 0 := by nlinarith [h]
      have hpos : 0 < lambda1 A - c := sub_pos.mpr (lt_of_not_ge hnot)
      have : 0 < (lambda1 A - c) * e2 u := mul_pos hpos hu2pos
      linarith
    have hge : c ≤ lambda1 A := by
      obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambda1 hA
      obtain ⟨x, hxne, hx2, hxA⟩ := exists_eigenvector_eq_of_eig hA i
      have hxA' : A *ᵥ x = lambda1 A • x := by rw [hxA, hi]
      have hquad : x ⬝ᵥ (A *ᵥ x) = lambda1 A * e2 x := quad_eigenvector hxA'
      have hlow := hlower x
      rw [hquad, hx2] at hlow
      simpa using hlow
    exact le_antisymm hle hge
  · obtain ⟨v, hv2ne, hvq⟩ := hmax
    have hv2pos : 0 < e2 v := lt_of_le_of_ne (e2_nonneg v) (Ne.symm hv2ne)
    have hge : C ≤ lambdamax A := by
      have h := rayleigh_upper hA v
      rw [hvq] at h
      by_contra hnot
      have h' : (C - lambdamax A) * e2 v ≤ 0 := by nlinarith [h]
      have hpos : 0 < C - lambdamax A := sub_pos.mpr (lt_of_not_ge hnot)
      have : 0 < (C - lambdamax A) * e2 v := mul_pos hpos hv2pos
      linarith
    have hle : lambdamax A ≤ C := by
      obtain ⟨i, hi⟩ := exists_eigenvalue_eq_eigMax hA
      have hi' : hA.eigenvalues i = lambdamax A := hi.trans (lambdamax_eq_eigMax hA).symm
      obtain ⟨x, hxne, hx2, hxA⟩ := exists_eigenvector_eq_of_eig hA i
      have hxA' : A *ᵥ x = lambdamax A • x := by rw [hxA, hi']
      have hquad : x ⬝ᵥ (A *ᵥ x) = lambdamax A * e2 x := quad_eigenvector hxA'
      have hup := hupper x
      rw [hquad, hx2] at hup
      simpa using hup
    exact le_antisymm hle hge

lemma matrix_one_quad {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = e2 x := by
  simp [e2, Matrix.one_mulVec]

lemma lambda1_lambdamax_one {n : ℕ} [NeZero n] :
    lambda1 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 ∧
      lambdamax (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp
  have hquad : ∀ x, x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = e2 x :=
    matrix_one_quad
  let u : Fin n → ℝ := Pi.single (⟨0, Nat.pos_of_neZero n⟩ : Fin n) 1
  have hu2 : e2 u = 1 := by
    rw [e2_eq_sum_sq]
    simp [u, Pi.single_apply]
  refine lambda1_lambdamax_eq_of_quadratic h1 (c := 1) (C := 1) ?_ ?_ ?_ ?_
  · intro x; rw [hquad]; linarith
  · intro x; rw [hquad]; linarith
  · exact ⟨u, by rw [hu2]; norm_num, by rw [hquad, hu2]; norm_num⟩
  · exact ⟨u, by rw [hu2]; norm_num, by rw [hquad, hu2]; norm_num⟩

noncomputable def interiorL : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), -(3/10 : ℝ); -(3/10 : ℝ), (1 : ℝ)]

lemma interiorL_isHermitian : interiorL.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interiorL]

lemma interiorL_quad (x : Fin 2 → ℝ) :
    x ⬝ᵥ (interiorL *ᵥ x) =
      x 0 ^ 2 - (3/5 : ℝ) * x 0 * x 1 + x 1 ^ 2 := by
  simp [interiorL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma interiorL_e2 (x : Fin 2 → ℝ) : e2 x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [e2_eq_sum_sq]
  simp [Fin.sum_univ_two]

lemma interiorL_lambda_eq :
    lambda1 interiorL = (7/10 : ℝ) ∧ lambdamax interiorL = (13/10 : ℝ) := by
  refine lambda1_lambdamax_eq_of_quadratic interiorL_isHermitian
    (c := (7/10 : ℝ)) (C := (13/10 : ℝ)) ?_ ?_ ?_ ?_
  · intro x
    rw [interiorL_quad, interiorL_e2]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · intro x
    rw [interiorL_quad, interiorL_e2]
    nlinarith [sq_nonneg (x 0 + x 1)]
  · let u : Fin 2 → ℝ := fun _ => (1 : ℝ)
    refine ⟨u, ?_, ?_⟩
    · rw [interiorL_e2]
      simp [u]
    · rw [interiorL_quad, interiorL_e2]
      simp [u]
      norm_num
  · let v : Fin 2 → ℝ := fun i => if i = 0 then (1 : ℝ) else -1
    refine ⟨v, ?_, ?_⟩
    · rw [interiorL_e2]
      simp [v, Fin.sum_univ_two]
    · rw [interiorL_quad, interiorL_e2]
      simp [v, Fin.sum_univ_two]
      norm_num

noncomputable def interiorDelta : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.sqrt (7/10 : ℝ), (0 : ℝ);
     (0 : ℝ), Real.sqrt (7/10 : ℝ);
     Real.sqrt (3/10 : ℝ), -Real.sqrt (3/10 : ℝ)]

lemma matSqrt_one_fin1 : matSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [matSqrt, cfcM]

lemma matInvSqrt_one_fin1 : matInvSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [matInvSqrt, cfcM]

lemma matInvSqrt_one_fin2 : matInvSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matInvSqrt, cfcM]

lemma Lmat_one_one :
    Lmat (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [Lmat]

lemma LbarMat_one_one :
    LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [LbarMat, Lmat, matInvSqrt, cfcM]

lemma Lmat_interior :
    Lmat interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) = interiorL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, interiorDelta, interiorL, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    have h7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have h10ne : Real.sqrt 10 ≠ 0 := by positivity
    field_simp [h10ne]
    nlinarith [h7, h3, h10]

lemma LbarMat_interior :
    LbarMat interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = interiorL := by
  rw [LbarMat, matInvSqrt_one_fin2, Matrix.one_mul, Matrix.mul_one, Lmat_interior]

lemma pinVec_one_zero :
    pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
  unfold pinVec
  simp [Lmat_one_one, Matrix.mulVec_zero]

lemma pinVec_interior_zero :
    pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 = 0 := by
  unfold pinVec
  simp [Lmat_interior, Matrix.mulVec_zero]

/-! ### Explicit literal counterexample I: scalar endpoint `ρ = 0` -/

noncomputable def scalarMeasure : Measure (Fin 2) :=
  uniformOn (Set.univ : Set (Fin 2))

instance scalarMeasure_prob : IsProbabilityMeasure scalarMeasure := by
  unfold scalarMeasure
  infer_instance

def scalarSign : Fin 2 → ℝ := fun i => if i = 0 then (1 : ℝ) else -1

def unit1 : Fin 1 → ℝ := fun _ => (1 : ℝ)

def scalarFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
  Filtration.const ℕ (⊥ : MeasurableSpace (Fin 2)) bot_le

def scalarX : ℕ → Fin 2 → Fin 1 → ℝ := fun t ω =>
  if t = 1 then (2 * scalarSign ω) • unit1 else 0

def scalarS : ℕ → Fin 2 → Fin 1 → ℝ := fun t ω =>
  if t = 0 then scalarSign ω • unit1 else 0

def scalarG : ℕ → Fin 2 → ℝ := fun t ω => if t = 0 then (1 : ℝ) else 0

def scalarXi : ℕ → Fin 2 → Fin 1 → ℝ := fun t ω =>
  if t = 0 then scalarSign ω • unit1 else 0

lemma scalar_integral (f : Fin 2 → ℝ) :
    ∫ ω : Fin 2, f ω ∂scalarMeasure = (f 0 + f 1) / 2 := by
  unfold scalarMeasure
  rw [integral_uniformOn_fin]
  simp [Fin.sum_univ_two]
  ring

lemma scalar_sign_mean :
    ∫ ω : Fin 2, scalarSign ω ∂scalarMeasure = 0 := by
  rw [scalar_integral]
  simp [scalarSign]

lemma scalar_sign_sq_mean :
    ∫ ω : Fin 2, (scalarSign ω) ^ 2 ∂scalarMeasure = 1 := by
  rw [scalar_integral]
  simp [scalarSign]

lemma inv_one_fin1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by
  ext i j; fin_cases i; fin_cases j; simp

lemma inv_one_fin2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma normD_one_fin1 (x : Fin 1 → ℝ) :
    normD (1 : Matrix (Fin 1) (Fin 1) ℝ) x = |x 0| := by
  unfold normD
  have h1 : x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) = x 0 ^ 2 := by
    simp [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
    ring
  rw [h1, Real.sqrt_sq_eq_abs]

lemma scalar_recurrence :
    ∀ t ω, scalarX (t + 1) ω = scalarX t ω -
      1 • (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
        (Lmat (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ scalarX t ω -
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ
            (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ (0 : Fin 1 → ℝ)))) +
      (1 * scalarG t ω) • scalarS t ω + scalarXi t ω := by
  intro t ω
  by_cases h0 : t = 0
  · subst t
    simp [scalarX, scalarS, scalarXi, scalarG, Lmat_one_one, inv_one_fin1,
      Matrix.mulVec_zero, unit1, two_mul, add_smul]
  · have hcases : t = 1 ∨ 2 ≤ t := by omega
    rcases hcases with h1 | h1
    · subst t
      simp [scalarX, scalarS, scalarXi, scalarG, Lmat_one_one, inv_one_fin1,
        Matrix.mulVec_zero]
    · have hne1 : t ≠ 1 := by omega
      have hnext : t + 1 ≠ 1 := by omega
      have hne0 : t ≠ 0 := by omega
      simp [scalarX, scalarS, scalarXi, scalarG, hne1, hnext, hne0,
        Lmat_one_one, inv_one_fin1, Matrix.mulVec_zero]

lemma scalar_control_bounds :
    ∀ t, ∀ᵐ ω ∂scalarMeasure,
      normD (1 : Matrix (Fin 1) (Fin 1) ℝ) (scalarS t ω) ≤ 1 ∧
        |scalarG t ω| ≤ 1 := by
  intro t
  apply Filter.Eventually.of_forall
  intro ω
  by_cases ht : t = 0
  · subst t
    fin_cases ω <;> simp [scalarS, scalarG, scalarSign, unit1, normD_one_fin1]
  · simp [scalarS, scalarG, ht, normD]

lemma scalar_noise_mean :
    ∀ t, scalarMeasure[fun ω => scalarXi t ω 0 | scalarFiltration t] =ᵐ[scalarMeasure] 0 := by
  intro t
  have hF : scalarFiltration t = ⊥ := by
    rw [scalarFiltration, Filtration.const_apply]
  rw [hF, condExp_bot]
  have hint : (∫ ω, scalarXi t ω 0 ∂scalarMeasure) = 0 := by
    by_cases ht : t = 0
    · subst t
      simpa [scalarXi, unit1] using scalar_sign_mean
    · simp [scalarXi, ht]
  simp only [hint]
  exact Filter.Eventually.of_forall (fun _ => rfl)

lemma scalar_noise_moment :
    ∀ t, scalarMeasure[fun ω => normD (1 : Matrix (Fin 1) (Fin 1) ℝ) (scalarXi t ω) ^ 2
      | scalarFiltration t] ≤ᵐ[scalarMeasure] fun _ => (1 : ℝ) := by
  intro t
  have hF : scalarFiltration t = ⊥ := by
    rw [scalarFiltration, Filtration.const_apply]
  rw [hF, condExp_bot]
  have hint : (∫ ω, normD (1 : Matrix (Fin 1) (Fin 1) ℝ) (scalarXi t ω) ^ 2
        ∂scalarMeasure) ≤ 1 := by
    by_cases ht : t = 0
    · subst t
      have hnorm : ∀ ω : Fin 2,
          normD (1 : Matrix (Fin 1) (Fin 1) ℝ) (scalarXi 0 ω) ^ 2 = 1 := by
        intro ω
        fin_cases ω <;> simp [scalarXi, scalarSign, unit1, normD_one_fin1]
      have h := scalar_integral (fun _ : Fin 2 => (1 : ℝ))
      simp only [hnorm]
      rw [h]
      norm_num
    · simp [scalarXi, ht, normD]
  exact Filter.Eventually.of_forall (fun _ => hint)

lemma scalar_violation :
    (∫ ω, normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (scalarX 1 ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ^ 2 ∂scalarMeasure) >
      (1 - 1 * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ 1 *
        normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (scalarX 0 (0 : Fin 2) - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ^ 2 +
        1 ^ 2 / (lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ 2 +
        1 ^ 2 / (1 * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) := by
  have hlam : lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) = 1 := by
    rw [LbarMat_one_one]
    exact (lambda1_lambdamax_one (n := 1)).1
  have hpin : pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := pinVec_one_zero
  have hnorm1 : ∀ ω : Fin 2,
      normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (scalarX 1 ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ^ 2 = 4 := by
    intro ω
    fin_cases ω <;> simp [scalarX, scalarSign, unit1, normD_one_fin1, hpin] <;> norm_num
  have hL : (∫ ω, normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (scalarX 1 ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ^ 2 ∂scalarMeasure) = 4 := by
    have h := scalar_integral (fun _ : Fin 2 => (4 : ℝ))
    simp only [hnorm1]
    rw [h]
    norm_num
  rw [hL, hlam, hpin]
  simp [scalarX]
  norm_num

lemma e2_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < e2 x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  have h1 : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hi
  have h2 := sq_le_e2 x i
  linarith

lemma posDef_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos h1 ?_
  intro x hx
  rw [star_trivial, Matrix.one_mulVec]
  exact e2_pos_of_ne_zero hx

lemma LbarMat_one_lambda :
    lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) = 1 ∧
    lambdamax (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) = 1 := by
  rw [LbarMat_one_one]
  exact lambda1_lambdamax_one

/-- Literal Part 1 counterexample at `ρ = 0`: the displayed hypotheses hold
for the past-trivial filtration `F_t = ⊥`, but the asserted bound fails with
`4 > 2` at `t = 1`. -/
theorem literal_counterexample_scalar :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (∃ b : Fin 1, True) ∧
    0 < lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) ∧
    (0 : ℝ) < 1 ∧
    (1 : ℝ) * lambdamax (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) ≤ 1 ∧
    0 ≤ 1 - 1 * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) ∧
    1 - 1 * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) < 1 ∧
    (∀ t ω, scalarX (t + 1) ω = scalarX t ω -
      1 • (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
        (Lmat (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ scalarX t ω -
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ
            (((1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ (0 : Fin 1 → ℝ)))) +
      (1 * scalarG t ω) • scalarS t ω + scalarXi t ω) ∧
    (∀ t, ∀ᵐ ω ∂scalarMeasure,
      normD (1 : Matrix (Fin 1) (Fin 1) ℝ) (scalarS t ω) ≤ 1 ∧
        |scalarG t ω| ≤ 1) ∧
    (∀ t, scalarMeasure[fun ω => scalarXi t ω 0 | scalarFiltration t]
      =ᵐ[scalarMeasure] 0) ∧
    (∀ t, scalarMeasure[fun ω => normD (1 : Matrix (Fin 1) (Fin 1) ℝ) (scalarXi t ω) ^ 2
      | scalarFiltration t] ≤ᵐ[scalarMeasure] fun _ => (1 : ℝ)) ∧
    (∫ ω, normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (scalarX 1 ω - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ^ 2 ∂scalarMeasure) >
      (1 - 1 * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ 1 *
        normD (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (scalarX 0 (0 : Fin 2) - pinVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) ^ 2 +
        1 ^ 2 / (lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) ^ 2 +
        1 ^ 2 / (1 * lambda1 (LbarMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)) := by
  obtain ⟨hlam1, hlammax1⟩ := LbarMat_one_lambda
  refine ⟨posDef_one, posDef_one, ⟨⟨0, Nat.zero_lt_one⟩, trivial⟩,
    by rw [hlam1]; norm_num, by norm_num, by rw [hlammax1]; norm_num,
    by rw [hlam1]; norm_num, by rw [hlam1]; norm_num,
    scalar_recurrence, scalar_control_bounds, scalar_noise_mean,
    scalar_noise_moment, scalar_violation⟩

/-! ### Explicit literal counterexample II: interior spectrum `ρ > 0` -/

noncomputable def interiorU : Fin 2 → ℝ := fun _ => Real.sqrt (1/2 : ℝ)

lemma interiorU_e2 : e2 interiorU = 1 := by
  rw [interiorL_e2]
  have h : (Real.sqrt (1/2 : ℝ)) ^ 2 = (1/2 : ℝ) := Real.sq_sqrt (by norm_num)
  simp [interiorU, h]
  norm_num

lemma interiorL_mulVec_U :
    interiorL *ᵥ interiorU = (7/10 : ℝ) • interiorU := by
  ext i
  fin_cases i <;>
    simp [interiorL, interiorU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

lemma Mmat_interior_mulVec_U :
    Mmat (10/13 : ℝ) interiorL *ᵥ interiorU = (6/13 : ℝ) • interiorU := by
  unfold Mmat
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, interiorL_mulVec_U]
  rw [smul_smul]
  have hcoef : (10/13 : ℝ) * (7/10) = 7/13 := by norm_num
  rw [hcoef]
  calc interiorU - (7/13 : ℝ) • interiorU
      = (1 : ℝ) • interiorU - (7/13 : ℝ) • interiorU := by rw [one_smul]
    _ = (1 - 7/13 : ℝ) • interiorU := by rw [sub_smul]
    _ = (6/13 : ℝ) • interiorU := by norm_num

abbrev Ω3 := Fin 2 × Fin 2 × Fin 2

noncomputable def interiorMeasure : Measure Ω3 :=
  uniformOn (Set.univ : Set Ω3)

instance interiorMeasure_prob : IsProbabilityMeasure interiorMeasure := by
  unfold interiorMeasure
  infer_instance

def intE0 : Ω3 → ℝ := fun ω => scalarSign ω.1
def intE1 : Ω3 → ℝ := fun ω => scalarSign ω.2.1
def intE2 : Ω3 → ℝ := fun ω => scalarSign ω.2.2

def intSign : ℕ → Ω3 → ℝ := fun t ω =>
  if t = 0 then intE0 ω else if t = 1 then intE1 ω else if t = 2 then intE2 ω else 0

noncomputable def intS : ℕ → Ω3 → Fin 2 → ℝ := fun t ω => intSign t ω • interiorU
noncomputable def intXi : ℕ → Ω3 → Fin 2 → ℝ := fun t ω => intSign t ω • interiorU
def intGamma : ℕ → Ω3 → ℝ := fun _ _ => (1 : ℝ)

def interiorFiltration : Filtration ℕ (inferInstance : MeasurableSpace Ω3) :=
  Filtration.const ℕ (⊥ : MeasurableSpace Ω3) bot_le

noncomputable def interiorX : ℕ → Ω3 → Fin 2 → ℝ
  | 0, _ => 0
  | t + 1, ω => Mmat (10/13 : ℝ) interiorL *ᵥ interiorX t ω +
      ((23/13 : ℝ) * intSign t ω) • interiorU

lemma interior_integral (f : Ω3 → ℝ) :
    ∫ ω, f ω ∂interiorMeasure = (1 / 8 : ℝ) * ∑ ω, f ω := by
  unfold interiorMeasure
  rw [integral_uniformOn_fin]
  norm_num

lemma sum_intE0 : ∑ ω : Ω3, intE0 ω = 0 := by
  simp only [intE0, Fintype.sum_prod_type, Fin.sum_univ_two, scalarSign]
  norm_num

lemma sum_intE1 : ∑ ω : Ω3, intE1 ω = 0 := by
  simp only [intE1, Fintype.sum_prod_type, Fin.sum_univ_two, scalarSign]
  norm_num

lemma sum_intE2 : ∑ ω : Ω3, intE2 ω = 0 := by
  simp only [intE2, Fintype.sum_prod_type, Fin.sum_univ_two, scalarSign]
  norm_num

lemma sum_sq_linear_int (a b c : ℝ) :
    ∑ ω : Ω3, (a * intE0 ω + b * intE1 ω + c * intE2 ω) ^ 2 =
      8 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [intE0, intE1, intE2, scalarSign]
  ring

lemma integral_sq_linear_int (a b c : ℝ) :
    ∫ ω, (a * intE0 ω + b * intE1 ω + c * intE2 ω) ^ 2 ∂interiorMeasure =
      a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [interior_integral, sum_sq_linear_int]
  ring

lemma integral_intSign (t : ℕ) :
    ∫ ω, intSign t ω ∂interiorMeasure = 0 := by
  by_cases h0 : t = 0
  · subst t
    have hsign : ∀ ω : Ω3, intSign 0 ω = intE0 ω := by intro ω; simp [intSign]
    simp only [hsign]
    rw [interior_integral, sum_intE0]
    ring
  · by_cases h1 : t = 1
    · subst t
      have hsum : ∑ ω : Ω3, intE1 ω = 0 := sum_intE1
      have hsign : ∀ ω : Ω3, intSign 1 ω = intE1 ω := by
        intro ω; simp [intSign]
      simp only [hsign]
      rw [interior_integral, hsum]; ring
    · by_cases h2 : t = 2
      · subst t
        have hsum : ∑ ω : Ω3, intE2 ω = 0 := sum_intE2
        have hsign : ∀ ω : Ω3, intSign 2 ω = intE2 ω := by
          intro ω; simp [intSign]
        simp only [hsign]
        rw [interior_integral, hsum]; ring
      · have hsign : ∀ ω : Ω3, intSign t ω = 0 := by
          intro ω; simp [intSign, h0, h1, h2]
        simp [hsign]

lemma integral_intSign_sq (t : ℕ) :
    ∫ ω, (intSign t ω) ^ 2 ∂interiorMeasure = if t < 3 then 1 else 0 := by
  by_cases h0 : t = 0
  · subst t
    have hsign : ∀ ω : Ω3, intSign 0 ω = intE0 ω := by intro ω; simp [intSign]
    simp only [hsign]
    have h := integral_sq_linear_int (1 : ℝ) 0 0
    simpa [intE0, intE1, intE2] using h
  · by_cases h1 : t = 1
    · subst t
      have hsign : ∀ ω : Ω3, intSign 1 ω = intE1 ω := by intro ω; simp [intSign]
      simp only [hsign]
      have h := integral_sq_linear_int 0 (1 : ℝ) 0
      have : (1 : ℝ) < 3 := by norm_num
      have hsign2 : ∀ ω : Ω3, intE1 ω ^ 2 =
          (0 * intE0 ω + 1 * intE1 ω + 0 * intE2 ω) ^ 2 := by
        intro ω; ring
      simp only [hsign2]
      rw [h]
      simp
    · by_cases h2 : t = 2
      · subst t
        have hsign : ∀ ω : Ω3, intSign 2 ω = intE2 ω := by intro ω; simp [intSign]
        simp only [hsign]
        have h := integral_sq_linear_int 0 0 (1 : ℝ)
        have hsign2 : ∀ ω : Ω3, intE2 ω ^ 2 =
            (0 * intE0 ω + 0 * intE1 ω + 1 * intE2 ω) ^ 2 := by
          intro ω; ring
        simp only [hsign2]
        rw [h]
        norm_num
      · have hsign : ∀ ω : Ω3, intSign t ω = 0 := by
          intro ω; simp [intSign, h0, h1, h2]
        have ht3 : ¬ t < 3 := by omega
        simp [hsign, ht3]

lemma normD_one_fin2_smul_U (a : ℝ) :
    normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (a • interiorU) = |a| := by
  unfold normD
  have h1 : (a • interiorU) ⬝ᵥ
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (a • interiorU)) = a ^ 2 := by
    rw [Matrix.one_mulVec]
    change e2 (a • interiorU) = a ^ 2
    rw [e2_smul, interiorU_e2]
    ring
  rw [h1, Real.sqrt_sq_eq_abs]

lemma abs_scalarSign_le_one (i : Fin 2) : |scalarSign i| ≤ 1 := by
  fin_cases i <;> simp [scalarSign]

lemma intSign_abs_le_one (t : ℕ) (ω : Ω3) : |intSign t ω| ≤ 1 := by
  by_cases h0 : t = 0
  · subst t
    have : intSign 0 ω = intE0 ω := by simp [intSign]
    rw [this]
    exact abs_scalarSign_le_one ω.1
  · by_cases h1 : t = 1
    · subst t
      have : intSign 1 ω = intE1 ω := by simp [intSign]
      rw [this]
      exact abs_scalarSign_le_one ω.2.1
    · by_cases h2 : t = 2
      · subst t
        have : intSign 2 ω = intE2 ω := by simp [intSign]
        rw [this]
        exact abs_scalarSign_le_one ω.2.2
      · have : intSign t ω = 0 := by simp [intSign, h0, h1, h2]
        rw [this]
        simp

lemma interior_control_bounds :
    ∀ t, ∀ᵐ ω ∂interiorMeasure,
      normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intS t ω) ≤ 1 ∧
        |intGamma t ω| ≤ 1 := by
  intro t
  apply Filter.Eventually.of_forall
  intro ω
  refine ⟨?_, ?_⟩
  · change normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intSign t ω • interiorU) ≤ 1
    rw [normD_one_fin2_smul_U]
    exact intSign_abs_le_one t ω
  · simp [intGamma]

lemma interior_noise_mean :
    ∀ t (k : Fin 2),
      interiorMeasure[fun ω => intXi t ω k | interiorFiltration t]
        =ᵐ[interiorMeasure] 0 := by
  intro t k
  have hF : interiorFiltration t = ⊥ := by
    rw [interiorFiltration, Filtration.const_apply]
  rw [hF, condExp_bot]
  have hint : (∫ ω, intXi t ω k ∂interiorMeasure) = 0 := by
    have hfun : (fun ω => intXi t ω k) = fun ω => interiorU k * intSign t ω := by
      funext ω
      simp [intXi, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun]
    have h2 : (∫ ω, interiorU k * intSign t ω ∂interiorMeasure) =
        interiorU k * (∫ ω, intSign t ω ∂interiorMeasure) := by
      exact integral_const_mul (μ := interiorMeasure) (interiorU k)
        (fun ω => intSign t ω)
    rw [h2, integral_intSign]
    ring
  simp only [hint]
  exact Filter.Eventually.of_forall (fun _ => rfl)

lemma interior_noise_moment :
    ∀ t, interiorMeasure[fun ω =>
        normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intXi t ω) ^ 2
        | interiorFiltration t] ≤ᵐ[interiorMeasure] fun _ => (1 : ℝ) := by
  intro t
  have hF : interiorFiltration t = ⊥ := by
    rw [interiorFiltration, Filtration.const_apply]
  rw [hF, condExp_bot]
  have hint : (∫ ω, normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intXi t ω) ^ 2
        ∂interiorMeasure) ≤ 1 := by
    have hnorm : ∀ ω : Ω3,
        normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intXi t ω) ^ 2 =
          (intSign t ω) ^ 2 := by
      intro ω
      change normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intSign t ω • interiorU) ^ 2 =
        (intSign t ω) ^ 2
      rw [normD_one_fin2_smul_U, sq_abs]
    simp only [hnorm]
    rw [integral_intSign_sq]
    split_ifs <;> norm_num
  exact Filter.Eventually.of_forall (fun _ => hint)

lemma interior_recurrence :
    ∀ t ω, interiorX (t + 1) ω =
      interiorX t ω -
        (10/13 : ℝ) • (((1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
          (Lmat interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ interiorX t ω -
            interiorDeltaᵀ *ᵥ
              (((1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ (0 : Fin 3 → ℝ)))) +
        ((10/13 : ℝ) * intGamma t ω) • intS t ω + intXi t ω := by
  intro t ω
  simp only [interiorX, intS, intXi, intGamma, Mmat, Lmat_interior, inv_one_fin2,
    Matrix.one_mulVec, Matrix.mulVec_zero, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.smul_mulVec, smul_smul, one_smul, sub_zero, mul_one, mul_zero]
  have hcoef : (10/13 : ℝ) * intSign t ω + intSign t ω =
      (23/13 : ℝ) * intSign t ω := by ring
  rw [add_assoc]
  rw [← add_smul, hcoef]

lemma interiorX_one (ω : Ω3) :
    interiorX 1 ω = ((23/13 : ℝ) * intSign 0 ω) • interiorU := by
  simp [interiorX, Matrix.mulVec_zero]


lemma interiorX_two (ω : Ω3) :
    interiorX 2 ω =
      ((23/13 : ℝ) * ((6/13 : ℝ) * intSign 0 ω + intSign 1 ω)) • interiorU := by
  have hstep : interiorX 2 ω =
      Mmat (10/13 : ℝ) interiorL *ᵥ interiorX 1 ω +
        ((23/13 : ℝ) * intSign 1 ω) • interiorU := by
    change interiorX (1 + 1) ω = _
    rw [interiorX]
  rw [hstep, interiorX_one, Matrix.mulVec_smul, Mmat_interior_mulVec_U, smul_smul]
  rw [← add_smul]
  congr 1
  ring

lemma interiorX_three (ω : Ω3) :
    interiorX 3 ω =
      ((23/13 : ℝ) * (((6/13 : ℝ) ^ 2 * intSign 0 ω) +
        (6/13 : ℝ) * intSign 1 ω + intSign 2 ω)) • interiorU := by
  have hstep : interiorX 3 ω =
      Mmat (10/13 : ℝ) interiorL *ᵥ interiorX 2 ω +
        ((23/13 : ℝ) * intSign 2 ω) • interiorU := by
    change interiorX (2 + 1) ω = _
    rw [interiorX]
  rw [hstep, interiorX_two, Matrix.mulVec_smul, Mmat_interior_mulVec_U, smul_smul]
  rw [← add_smul]
  congr 1
  ring

lemma interior_violation :
    (∫ ω, normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (interiorX 3 ω - pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2
        ∂interiorMeasure) >
      (1 - (10/13 : ℝ) * lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) ^ 3 *
        normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (interiorX 0 ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)) -
            pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2 +
        1 ^ 2 / (lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) ^ 2 +
        1 ^ 2 / ((10/13 : ℝ) * lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hlam : lambda1 (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (7/10 : ℝ) := by
    rw [LbarMat_interior]
    exact interiorL_lambda_eq.1
  have hpin : pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 = 0 :=
    pinVec_interior_zero
  have hnorm : ∀ ω : Ω3,
      normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (interiorX 3 ω - pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2 =
      ((23/13 : ℝ) ^ 2) *
        ((((6/13 : ℝ) ^ 2) * intE0 ω + (6/13 : ℝ) * intE1 ω + intE2 ω) ^ 2) := by
    intro ω
    have hsign0 : intSign 0 ω = intE0 ω := by simp [intSign]
    have hsign1 : intSign 1 ω = intE1 ω := by simp [intSign]
    have hsign2 : intSign 2 ω = intE2 ω := by simp [intSign]
    rw [hpin, sub_zero, interiorX_three, hsign0, hsign1, hsign2]
    rw [normD_one_fin2_smul_U, sq_abs, mul_pow]
  have hLHS : (∫ ω, normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (interiorX 3 ω - pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2
        ∂interiorMeasure) = 19012789 / 4826809 := by
    simp only [hnorm]
    have hconst : (∫ ω, ((23/13 : ℝ) ^ 2) *
        ((((6/13 : ℝ) ^ 2) * intE0 ω + (6/13 : ℝ) * intE1 ω + intE2 ω) ^ 2)
        ∂interiorMeasure) = ((23/13 : ℝ) ^ 2) *
          ∫ ω, ((((6/13 : ℝ) ^ 2) * intE0 ω + (6/13 : ℝ) * intE1 ω +
            intE2 ω) ^ 2) ∂interiorMeasure := by
      exact integral_const_mul (μ := interiorMeasure) ((23/13 : ℝ) ^ 2)
        (fun ω => (((6/13 : ℝ) ^ 2) * intE0 ω + (6/13 : ℝ) * intE1 ω + intE2 ω) ^ 2)
    rw [hconst]
    have hlin : (∫ ω, ((((6/13 : ℝ) ^ 2) * intE0 ω + (6/13 : ℝ) * intE1 ω +
          intE2 ω) ^ 2) ∂interiorMeasure) =
        (((6/13 : ℝ) ^ 2) ^ 2 + (6/13 : ℝ) ^ 2 + (1 : ℝ) ^ 2) := by
      have h := integral_sq_linear_int ((6/13 : ℝ) ^ 2) (6/13 : ℝ) (1 : ℝ)
      simpa using h
    rw [hlin]
    norm_num
  have hRHS : (1 - (10/13 : ℝ) * lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) ^ 3 *
        normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (interiorX 0 ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)) -
            pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2 +
        1 ^ 2 / (lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) ^ 2 +
        1 ^ 2 / ((10/13 : ℝ) * lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 191 / 49 := by
    rw [hlam, hpin]
    simp [interiorX, normD]
    norm_num
  rw [hLHS, hRHS]
  norm_num

/-- Literal Part 1 counterexample at an interior eigenvalue: the displayed
hypotheses hold with `L_{II} = [[1,-3/10],[-3/10,1]]`, `η = 10/13`, `ρ = 6/13`,
but the asserted bound fails with `19012789/4826809 > 191/49` at `t = 3`. -/
theorem literal_counterexample_interior :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (∃ b : Fin 3, True) ∧
    Lmat interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) = interiorL ∧
    0 < lambda1 (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (0 : ℝ) < 10/13 ∧
    (10/13 : ℝ) * lambdamax (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 ∧
    0 ≤ 1 - (10/13 : ℝ) * lambda1 (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    1 - (10/13 : ℝ) * lambda1 (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 ∧
    (∀ t ω, interiorX (t + 1) ω =
      interiorX t ω -
        (10/13 : ℝ) • (((1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
          (Lmat interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ interiorX t ω -
            interiorDeltaᵀ *ᵥ
              (((1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *ᵥ (0 : Fin 3 → ℝ)))) +
        ((10/13 : ℝ) * intGamma t ω) • intS t ω + intXi t ω) ∧
    (∀ t, ∀ᵐ ω ∂interiorMeasure,
      normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intS t ω) ≤ 1 ∧
        |intGamma t ω| ≤ 1) ∧
    (∀ t (k : Fin 2),
      interiorMeasure[fun ω => intXi t ω k | interiorFiltration t]
        =ᵐ[interiorMeasure] 0) ∧
    (∀ t, interiorMeasure[fun ω =>
        normD (1 : Matrix (Fin 2) (Fin 2) ℝ) (intXi t ω) ^ 2
        | interiorFiltration t] ≤ᵐ[interiorMeasure] fun _ => (1 : ℝ)) ∧
    (∫ ω, normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (interiorX 3 ω - pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2
        ∂interiorMeasure) >
      (1 - (10/13 : ℝ) * lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) ^ 3 *
        normD (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (interiorX 0 ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)) -
            pinVec interiorDelta (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ^ 2 +
        1 ^ 2 / (lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) ^ 2 +
        1 ^ 2 / ((10/13 : ℝ) * lambda1 (LbarMat interiorDelta
          (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hlam_eq := interiorL_lambda_eq
  have hlam : lambda1 (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (7/10 : ℝ) := by
    rw [LbarMat_interior]; exact hlam_eq.1
  have hmax : lambdamax (LbarMat interiorDelta
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (13/10 : ℝ) := by
    rw [LbarMat_interior]; exact hlam_eq.2
  refine ⟨posDef_one, posDef_one, ⟨⟨0, by norm_num⟩, trivial⟩, Lmat_interior,
    ?_, by norm_num, ?_, ?_, ?_, interior_recurrence, interior_control_bounds,
    interior_noise_mean, interior_noise_moment, interior_violation⟩
  · rw [hlam]; norm_num
  · rw [hmax]; norm_num
  · rw [hlam]; norm_num
  · rw [hlam]; norm_num

end LeanProofs.Prop2
