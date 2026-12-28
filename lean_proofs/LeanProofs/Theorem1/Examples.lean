import LeanProofs.Theorem1

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.header false
set_option linter.style.longLine false

open Matrix
open LeanProofs.Theorem1

namespace Witness

abbrev Wκ := Fin 2
abbrev Wα := Fin 2
abbrev Wβ := Fin 1
abbrev Wd : Wκ → ℕ := fun _ => 1

def WE (k : Wκ) : Matrix Wα (Fin (Wd k)) ℝ :=
  fun i _ => if i = k then (1 : ℝ) else 0

def WSig (k : Wκ) : Matrix (Fin (Wd k)) (Fin (Wd k)) ℝ := 1

def Wδ : Matrix Wα Wβ ℝ := fun _ _ => 1

def Wc : Wα → ℝ := fun i => if i = 0 then 1 else 2

lemma WE_block : BlockDecomp Wd WE := by
  constructor
  · intro k
    ext i j
    fin_cases i; fin_cases j; fin_cases k <;> simp [WE, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k l hkl
    ext i j
    fin_cases i; fin_cases j; fin_cases k <;> fin_cases l <;>
      simp_all [WE, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WE, Wd, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

lemma posDef_fin1 {A : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 < A 0 0) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i; fin_cases j
    rfl
  · intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    have hpos : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    simp [dotProduct, Matrix.mulVec, Pi.star_apply]
    nlinarith

lemma WSig_posDef (k : Wκ) : (WSig k).PosDef := by
  unfold WSig
  exact Matrix.PosDef.one

lemma WM_eq_one : M WE WSig = 1 := by
  unfold M SigBarInv
  have hinv : ∀ k : Wκ, (WSig k)⁻¹ = 1 := by
    intro k
    unfold WSig
    apply Matrix.inv_eq_right_inv
    simp
  simp only [hinv, Matrix.mul_one]
  exact WE_block.sum_mul

lemma WL_entry : (L WE WSig Wδ) 0 0 = 2 := by
  unfold L
  rw [WM_eq_one]
  simp [Wδ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

lemma WL_posDef : (L WE WSig Wδ).PosDef := by
  apply posDef_fin1
  rw [WL_entry]
  norm_num

end Witness

namespace Witness

lemma WL_eq_2 : L WE WSig Wδ = (!![2] : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  exact WL_entry

lemma WL_inv_eq : (L WE WSig Wδ)⁻¹ = (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [WL_eq_2]
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_apply]
  simp [Fin.sum_univ_one]

def WQ : Matrix Wβ (Fin (Wd 1)) ℝ := fun _ _ => 1
def Wxhat : Wβ → ℝ := fun _ => 2
def Wxtrue : Wβ → ℝ := fun _ => 1

lemma WA1 : A WE Wδ 1 = WQᵀ := by
  ext i j
  fin_cases i; fin_cases j
  simp [A, Wδ, WE, WQ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

lemma Whc : (WE 1)ᵀ *ᵥ Wc = WQᵀ *ᵥ Wxhat := by
  ext i
  fin_cases i
  simp [Matrix.mulVec_apply, dotProduct, Matrix.transpose_apply, Fin.sum_univ_one,
    Fin.sum_univ_two, WE, Wc, WQ, Wxhat]

lemma Whnoise : Wc = Wδ *ᵥ Wxtrue + WE 1 *ᵥ (fun _ : Fin (Wd 1) => (1 : ℝ)) := by
  funext i
  fin_cases i <;>
    norm_num [WE, Wδ, Wc, Wxtrue, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two]

lemma WSmat0_entry : (Smat WE WSig Wδ 0) 0 0 = 1 / 2 := by
  unfold Smat
  rw [WL_inv_eq]
  simp [WSig, A, WE, Wδ, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.one_apply]
  norm_num

lemma WSmat0_ne_zero : Smat WE WSig Wδ 0 ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h 0) 0
  rw [WSmat0_entry] at h0
  norm_num at h0

example : (∃ x0, looObj WE WSig Wδ Wc 0 x0 = Tremoved WE WSig Wδ Wc 0) ∧
    (∀ x : Wβ → ℝ, Tremoved WE WSig Wδ Wc 0 ≤ looObj WE WSig Wδ Wc 0 x) ∧
    DeltaE WE WSig Wδ Wc 0 =
      hBlock WE WSig Wδ Wc 0 ⬝ᵥ (psInv (Smat WE WSig Wδ 0) *ᵥ hBlock WE WSig Wδ Wc 0) ∧
    ((Smat WE WSig Wδ 0).PosDef →
      DeltaE WE WSig Wδ Wc 0 =
        hBlock WE WSig Wδ Wc 0 ⬝ᵥ ((Smat WE WSig Wδ 0)⁻¹ *ᵥ hBlock WE WSig Wδ Wc 0)) ∧
    (Smat WE WSig Wδ 0 = 0 → DeltaE WE WSig Wδ Wc 0 = 0) :=
  part1_leave_one_out_drop (E := WE) (Sig := WSig) (δ := Wδ) (c := Wc)
    WE_block WSig_posDef WL_posDef 0

example : Smat WE WSig Wδ 1 = WSig 1 - WQᵀ * (L WE WSig Wδ)⁻¹ * WQ ∧
    hBlock WE WSig Wδ Wc 1 = WQᵀ *ᵥ (Wxhat - xStar WE WSig Wδ Wc) ∧
    DeltaE WE WSig Wδ Wc 1 =
      (WQᵀ *ᵥ (Wxhat - xStar WE WSig Wδ Wc)) ⬝ᵥ
        (psInv (WSig 1 - WQᵀ * (L WE WSig Wδ)⁻¹ * WQ) *ᵥ
          (WQᵀ *ᵥ (Wxhat - xStar WE WSig Wδ Wc))) ∧
    ((WSig 1 - WQᵀ * (L WE WSig Wδ)⁻¹ * WQ).PosDef →
      DeltaE WE WSig Wδ Wc 1 =
        (WQᵀ *ᵥ (Wxhat - xStar WE WSig Wδ Wc)) ⬝ᵥ
          ((WSig 1 - WQᵀ * (L WE WSig Wδ)⁻¹ * WQ)⁻¹ *ᵥ
            (WQᵀ *ᵥ (Wxhat - xStar WE WSig Wδ Wc)))) :=
  part2_observation_localization (E := WE) (Sig := WSig) (δ := Wδ) (c := Wc)
    WE_block WSig_posDef WL_posDef 1 WQ Wxhat WA1 Whc

example : supLogLikH0 WE WSig Wδ Wc 1 =
      gaussConst WE WSig - (1 / 2) * Tstat WE WSig Wδ Wc ∧
    supLogLikH1 WE WSig Wδ Wc 1 =
      gaussConst WE WSig - (1 / 2) * Tremoved WE WSig Wδ Wc 1 ∧
    2 * Real.log (supLikelihoodH1 WE WSig Wδ Wc 1 / supLikelihoodH0 WE WSig Wδ Wc 1) =
      DeltaE WE WSig Wδ Wc 1 :=
  part3_glrt_optimality (E := WE) (Sig := WSig) (δ := Wδ) (c := Wc)
    WE_block WSig_posDef WL_posDef 1


example :
    let tildeΔ : Fin (Wd 1) → ℝ := matInvSqrt (WSig 1) *ᵥ (fun _ : Fin (Wd 1) => (1 : ℝ))
    let H : Matrix (Fin (Wd 1)) (Fin (Wd 1)) ℝ := Hmat WE WSig Wδ 1
    hBlock WE WSig Wδ Wc 1 ⬝ᵥ ((WSig 1)⁻¹ *ᵥ hBlock WE WSig Wδ Wc 1) =
      tildeΔ ⬝ᵥ ((1 - H) *ᵥ ((1 - H) *ᵥ tildeΔ)) ∧
    DeltaE WE WSig Wδ Wc 1 = tildeΔ ⬝ᵥ ((1 - H) *ᵥ tildeΔ) ∧
    Tstat WE WSig Wδ Wc = tildeΔ ⬝ᵥ ((1 - H) *ᵥ tildeΔ) ∧
    Smat WE WSig Wδ 1 = matSqrt (WSig 1) * (1 - H) * matSqrt (WSig 1) ∧
    Hᵀ = H :=
  remark3_leverage_blind_spot (E := WE) (Sig := WSig) (δ := Wδ) (c := Wc)
    WE_block WSig_posDef WL_posDef 1 Wxtrue (fun _ : Fin (Wd 1) => (1 : ℝ)) Whnoise

example :
    (WE 0)ᵀ * P WE WSig Wδ * SigBar WE WSig * (P WE WSig Wδ)ᵀ * WE 0 =
      Smat WE WSig Wδ 0 ∧
    (Smat WE WSig Wδ 0).rank = (Qblock WE WSig Wδ 0).rank :=
  null_covariance_rank_identities (E := WE) (Sig := WSig) (δ := Wδ)
    WE_block WSig_posDef WL_posDef 0

end Witness
