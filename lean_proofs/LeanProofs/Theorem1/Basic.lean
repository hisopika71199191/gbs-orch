import Mathlib

/-! # Basic linear-algebra helpers for Theorem 1

Functional calculus (pseudoinverse, square root) and block decomposition lemmas.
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
open Matrix

namespace LeanProofs.Theorem1

section CFC

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem contOn_spectrum (A : Matrix n n ℝ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_spectrum A).continuousOn f

noncomputable def cfcM (A : Matrix n n ℝ) (f : ℝ → ℝ) : Matrix n n ℝ := cfc f A

lemma cfcM_id (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    cfcM A (fun x : ℝ => x) = A :=
  cfc_id ℝ A hA.isHermitian.isSelfAdjoint

lemma cfcM_mul (A : Matrix n n ℝ) (f g : ℝ → ℝ) :
    cfcM A (fun x => f x * g x) = cfcM A f * cfcM A g := by
  unfold cfcM
  rw [cfc_mul f g A (contOn_spectrum A f) (contOn_spectrum A g)]

lemma cfcM_mul_id (A : Matrix n n ℝ) (hA : A.PosSemidef) (f : ℝ → ℝ) :
    cfcM A f * A = cfcM A (fun x => f x * x) := by
  have hid := cfcM_id A hA
  unfold cfcM at hid ⊢
  rw [show cfc f A * A = cfc f A * cfc (fun x : ℝ => x) A from by rw [hid]]
  rw [← cfc_mul f (fun x => x) A (contOn_spectrum A f) (contOn_spectrum A _)]

lemma cfcM_id_mul (A : Matrix n n ℝ) (hA : A.PosSemidef) (f : ℝ → ℝ) :
    A * cfcM A f = cfcM A (fun x => x * f x) := by
  have hid := cfcM_id A hA
  unfold cfcM at hid ⊢
  rw [show A * cfc f A = cfc (fun x : ℝ => x) A * cfc f A from by rw [hid]]
  rw [← cfc_mul (fun x => x) f A (contOn_spectrum A _) (contOn_spectrum A f)]

lemma cfcM_transpose (A : Matrix n n ℝ) (f : ℝ → ℝ) :
    (cfcM A f)ᵀ = cfcM A f := by
  unfold cfcM
  have hs : IsSelfAdjoint (cfc f A) := IsSelfAdjoint.cfc
  ext i j
  rw [transpose_apply]
  have h := congr_fun (congr_fun (show star (cfc f A) = cfc f A from hs) i) j
  simpa [star_eq_conjTranspose, conjTranspose_apply] using h

lemma cfcM_one (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    cfcM A (fun _ : ℝ => 1) = 1 := by
  unfold cfcM
  exact cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint

lemma cfcM_congr (A : Matrix n n ℝ) {f g : ℝ → ℝ}
    (h : ∀ x ∈ spectrum ℝ A, f x = g x) : cfcM A f = cfcM A g := by
  unfold cfcM
  exact cfc_congr h

noncomputable def psInv (A : Matrix n n ℝ) : Matrix n n ℝ :=
  cfcM A (fun x : ℝ => if x = 0 then 0 else x⁻¹)

lemma psInv_transpose (A : Matrix n n ℝ) : (psInv A)ᵀ = psInv A :=
  cfcM_transpose A _

lemma psInv_mul_self_mul (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    A * psInv A * A = A := by
  have hid := cfcM_id A hA
  unfold psInv
  rw [cfcM_id_mul A hA, cfcM_mul_id A hA]
  trans cfcM A (fun x : ℝ => x)
  · apply cfcM_congr
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · simp [hx0]
  · exact hid

lemma psInv_mul_self (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    psInv A * A * psInv A = psInv A := by
  unfold psInv
  rw [cfcM_mul_id A hA, ← cfcM_mul]
  apply cfcM_congr
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp [hx0]

lemma psInv_comm (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    A * psInv A = psInv A * A := by
  unfold psInv
  rw [cfcM_id_mul A hA, cfcM_mul_id A hA]
  apply cfcM_congr
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp [hx0]

lemma psInv_eq_inv (A : Matrix n n ℝ) (hA : A.PosDef) : psInv A = A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmul : A * psInv A = 1 := by
    unfold psInv
    rw [cfcM_id_mul A hA.posSemidef]
    trans cfcM A (fun _ : ℝ => 1)
    · apply cfcM_congr
      intro x hx
      have hxne : x ≠ 0 := by
        rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        rcases hx with ⟨i, rfl⟩
        exact ne_of_gt (hA.eigenvalues_pos i)
      simp [hxne]
    · exact cfcM_one A hA.posSemidef
  calc psInv A = (A⁻¹ * A) * psInv A := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
    _ = A⁻¹ * (A * psInv A) := by rw [Matrix.mul_assoc]
    _ = A⁻¹ * 1 := by rw [hmul]
    _ = A⁻¹ := by rw [Matrix.mul_one]

noncomputable def matSqrt (A : Matrix n n ℝ) : Matrix n n ℝ :=
  cfcM A Real.sqrt

lemma matSqrt_transpose (A : Matrix n n ℝ) : (matSqrt A)ᵀ = matSqrt A :=
  cfcM_transpose A _

lemma matSqrt_mul_self (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    matSqrt A * matSqrt A = A := by
  unfold matSqrt
  rw [← cfcM_mul]
  trans cfcM A (fun x : ℝ => x)
  · apply cfcM_congr
    intro x hx
    have hx0 : 0 ≤ x := by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact hA.eigenvalues_nonneg i
    exact Real.mul_self_sqrt hx0
  · exact cfcM_id A hA

noncomputable def matInvSqrt (A : Matrix n n ℝ) : Matrix n n ℝ :=
  cfcM A (fun x : ℝ => (Real.sqrt x)⁻¹)

lemma matInvSqrt_transpose (A : Matrix n n ℝ) : (matInvSqrt A)ᵀ = matInvSqrt A :=
  cfcM_transpose A _

lemma matInvSqrt_mul_matSqrt (A : Matrix n n ℝ) (hA : A.PosDef) :
    matInvSqrt A * matSqrt A = 1 := by
  unfold matInvSqrt matSqrt
  rw [← cfcM_mul]
  trans cfcM A (fun _ : ℝ => 1)
  · apply cfcM_congr
    intro x hx
    have hxpos : 0 < x := by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact hA.eigenvalues_pos i
    have hsqrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
    exact inv_mul_cancel₀ hsqrt
  · exact cfcM_one A hA.posSemidef

lemma matSqrt_mul_matInvSqrt (A : Matrix n n ℝ) (hA : A.PosDef) :
    matSqrt A * matInvSqrt A = 1 := by
  unfold matInvSqrt matSqrt
  rw [← cfcM_mul]
  trans cfcM A (fun _ : ℝ => 1)
  · apply cfcM_congr
    intro x hx
    have hxpos : 0 < x := by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact hA.eigenvalues_pos i
    have hsqrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
    exact mul_inv_cancel₀ hsqrt
  · exact cfcM_one A hA.posSemidef

lemma matInvSqrt_mul_self (A : Matrix n n ℝ) (hA : A.PosDef) :
    matInvSqrt A * matInvSqrt A = A⁻¹ := by
  unfold matInvSqrt
  rw [← cfcM_mul]
  trans cfcM A (fun x : ℝ => if x = 0 then 0 else x⁻¹)
  · apply cfcM_congr
    intro x hx
    have hxpos : 0 < x := by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact hA.eigenvalues_pos i
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hsqrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    rw [← mul_inv, hsq]
    simp [hxne]
  · rw [← psInv_eq_inv A hA]; rfl

end CFC

section Block

variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

structure BlockDecomp {κ : Type*} [Fintype κ] (d : κ → ℕ)
    (E : (k : κ) → Matrix α (Fin (d k)) ℝ) : Prop where
  self_mul : ∀ k, (E k)ᵀ * E k = 1
  orth_mul : ∀ k l, k ≠ l → (E k)ᵀ * E l = 0
  sum_mul : ∑ k, E k * (E k)ᵀ = 1

variable {d : κ → ℕ} {E : (k : κ) → Matrix α (Fin (d k)) ℝ}
variable (hE : BlockDecomp d E)
include hE

lemma block_decomp_apply (v : α → ℝ) : ∑ k, E k *ᵥ ((E k)ᵀ *ᵥ v) = v := by
  simp_rw [Matrix.mulVec_mulVec]
  rw [← Matrix.sum_mulVec, hE.sum_mul, Matrix.one_mulVec]

lemma block_orth_apply (k l : κ) (hkl : k ≠ l) (v : Fin (d l) → ℝ) :
    ((E k)ᵀ) *ᵥ ((E l) *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec, hE.orth_mul k l hkl]
  simp

lemma block_self_apply (k : κ) (v : Fin (d k) → ℝ) :
    ((E k)ᵀ) *ᵥ ((E k) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hE.self_mul k]
  simp

variable {Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ}

noncomputable def SigBar (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ) : Matrix α α ℝ :=
  ∑ k, E k * Sig k * (E k)ᵀ

noncomputable def SigBarInv (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ) : Matrix α α ℝ :=
  ∑ k, E k * (Sig k)⁻¹ * (E k)ᵀ

lemma SigBarInv_mul_block (k : κ) : SigBarInv E Sig * E k = E k * (Sig k)⁻¹ := by
  unfold SigBarInv
  rw [Matrix.sum_mul, Finset.sum_eq_single k]
  · simp only [Matrix.mul_assoc]
    rw [hE.self_mul k, Matrix.mul_one]
  · intro l hl hlk
    simp only [Matrix.mul_assoc]
    rw [hE.orth_mul l k hlk]
    simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma block_transpose_mul_SigBarInv (k : κ) :
    (E k)ᵀ * SigBarInv E Sig = (Sig k)⁻¹ * (E k)ᵀ := by
  unfold SigBarInv
  rw [Matrix.mul_sum, Finset.sum_eq_single k]
  · simp only [← Matrix.mul_assoc]
    rw [hE.self_mul k, Matrix.one_mul]
  · intro l hl hlk
    simp only [← Matrix.mul_assoc]
    rw [hE.orth_mul k l (Ne.symm hlk)]
    simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma block_transpose_mul_SigBarInv_mul_block_self (k : κ) :
    (E k)ᵀ * SigBarInv E Sig * E k = (Sig k)⁻¹ := by
  rw [block_transpose_mul_SigBarInv hE k]
  rw [Matrix.mul_assoc, hE.self_mul k, Matrix.mul_one]

lemma block_transpose_mul_SigBarInv_mul_block_of_ne {k l : κ} (hkl : k ≠ l) :
    (E k)ᵀ * SigBarInv E Sig * E l = 0 := by
  rw [block_transpose_mul_SigBarInv hE k]
  rw [Matrix.mul_assoc, hE.orth_mul k l hkl, Matrix.mul_zero]

lemma SigBar_mul_block (k : κ) : SigBar E Sig * E k = E k * Sig k := by
  unfold SigBar
  rw [Matrix.sum_mul, Finset.sum_eq_single k]
  · simp only [Matrix.mul_assoc]
    rw [hE.self_mul k, Matrix.mul_one]
  · intro l hl hlk
    simp only [Matrix.mul_assoc]
    rw [hE.orth_mul l k hlk]
    simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma block_transpose_mul_SigBar (k : κ) :
    (E k)ᵀ * SigBar E Sig = Sig k * (E k)ᵀ := by
  unfold SigBar
  rw [Matrix.mul_sum, Finset.sum_eq_single k]
  · simp only [← Matrix.mul_assoc]
    rw [hE.self_mul k, Matrix.one_mul]
  · intro l hl hlk
    simp only [← Matrix.mul_assoc]
    rw [hE.orth_mul k l (Ne.symm hlk)]
    simp
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma block_transpose_mul_SigBar_mul_block_self (k : κ) :
    (E k)ᵀ * SigBar E Sig * E k = Sig k := by
  rw [block_transpose_mul_SigBar hE k, Matrix.mul_assoc, hE.self_mul k, Matrix.mul_one]

lemma SigBar_mul_SigBarInv (hSig : ∀ k, (Sig k).PosDef) :
    SigBar E Sig * SigBarInv E Sig = 1 := by
  calc SigBar E Sig * SigBarInv E Sig
      = ∑ k, (SigBar E Sig * E k) * ((Sig k)⁻¹ * (E k)ᵀ) := by
        unfold SigBarInv
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Matrix.mul_assoc]
    _ = ∑ k, E k * (Sig k * (Sig k)⁻¹) * (E k)ᵀ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [SigBar_mul_block hE k, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Sig k) ((Sig k)⁻¹) (E k)ᵀ]
    _ = ∑ k, E k * (E k)ᵀ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Matrix.mul_nonsing_inv (Sig k)
          ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)]
        rw [Matrix.mul_one]
    _ = 1 := hE.sum_mul

lemma SigBarInv_mul_SigBar (hSig : ∀ k, (Sig k).PosDef) :
    SigBarInv E Sig * SigBar E Sig = 1 := by
  calc SigBarInv E Sig * SigBar E Sig
      = ∑ k, (SigBarInv E Sig * E k) * (Sig k * (E k)ᵀ) := by
        unfold SigBar
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Matrix.mul_assoc]
    _ = ∑ k, E k * ((Sig k)⁻¹ * Sig k) * (E k)ᵀ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [SigBarInv_mul_block hE k, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Sig k)⁻¹ (Sig k) (E k)ᵀ]
    _ = ∑ k, E k * (E k)ᵀ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Matrix.nonsing_inv_mul (Sig k)
          ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)]
        rw [Matrix.mul_one]
    _ = 1 := hE.sum_mul

lemma SigBarInv_transpose (hSig : ∀ k, (Sig k).PosDef) :
    (SigBarInv E Sig)ᵀ = SigBarInv E Sig := by
  unfold SigBarInv
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsym : (Sig k)ᵀ = Sig k := by
    have h := (hSig k).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hinv : ((Sig k)⁻¹)ᵀ = (Sig k)⁻¹ := by
    have h := (hSig k).isHermitian.inv
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hinv, ← Matrix.mul_assoc]

lemma SigBar_transpose (hSig : ∀ k, (Sig k).PosDef) :
    (SigBar E Sig)ᵀ = SigBar E Sig := by
  unfold SigBar
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsym : (Sig k)ᵀ = Sig k := by
    have h := (hSig k).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hsym]
  rw [Matrix.mul_assoc]

end Block

end LeanProofs.Theorem1
