import Mathlib
import LeanProofs.Theorem1.Basic

/-! # Core formalization of Theorem 1 and Remark 3

Algebraic definitions and proofs of the leave-one-out drop, observation localization,
profile likelihood, and leverage blind-spot identities.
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

section Core

variable {κ α β : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {d : κ → ℕ} {E : (k : κ) → Matrix α (Fin (d k)) ℝ}
variable {Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
variable (δ : Matrix α β ℝ) (c : α → ℝ)

noncomputable def M (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ) : Matrix α α ℝ :=
  SigBarInv E Sig

noncomputable def L (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) : Matrix β β ℝ :=
  δᵀ * M E Sig * δ

noncomputable def P (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) : Matrix α α ℝ :=
  1 - δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig

lemma M_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef) :
    (M E Sig)ᵀ = M E Sig :=
  SigBarInv_transpose (E := E) (Sig := Sig) hE hSig

lemma L_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef) :
    (L E Sig δ)ᵀ = L E Sig δ := by
  unfold L
  rw [Matrix.transpose_mul, Matrix.transpose_mul, M_transpose (E := E) (Sig := Sig) hE hSig,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc, Matrix.transpose_transpose]

lemma L_mul_inv (hL : (L E Sig δ).PosDef) : L E Sig δ * (L E Sig δ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (L E Sig δ) ((Matrix.isUnit_iff_isUnit_det (L E Sig δ)).mp hL.isUnit)

lemma L_inv_mul (hL : (L E Sig δ).PosDef) : (L E Sig δ)⁻¹ * L E Sig δ = 1 :=
  Matrix.nonsing_inv_mul (L E Sig δ) ((Matrix.isUnit_iff_isUnit_det (L E Sig δ)).mp hL.isUnit)

lemma L_transpose_of_posDef (hL : (L E Sig δ).PosDef) : (L E Sig δ)ᵀ = L E Sig δ := by
  have h := hL.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma inv_transpose_of_posDef {A : Matrix β β ℝ} (hA : A.PosDef) :
    (A⁻¹)ᵀ = A⁻¹ := by
  have hAt : Aᵀ = A := by
    have h := hA.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hmul_t : (A⁻¹)ᵀ * A = 1 := by
    have h := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, hAt, Matrix.transpose_one] at h
    exact h
  calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * (1 : Matrix β β ℝ) := by rw [Matrix.mul_one]
    _ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [hmul]
    _ = ((A⁻¹)ᵀ * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix β β ℝ) * A⁻¹ := by rw [hmul_t]
    _ = A⁻¹ := by rw [Matrix.one_mul]

lemma dot_symm {A : Matrix α α ℝ} (hA : Aᵀ = A) (x y : α → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have h := Matrix.dotProduct_transpose_mulVec A x y
  rw [hA] at h
  exact h

lemma P_mul_delta (hL : (L E Sig δ).PosDef) : P E Sig δ * δ = 0 := by
  unfold P
  rw [Matrix.sub_mul, Matrix.one_mul]
  have h : δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig * δ = δ := by
    calc δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig * δ
        = δ * ((L E Sig δ)⁻¹ * ((δᵀ * M E Sig) * δ)) := by simp only [Matrix.mul_assoc]
      _ = δ * ((L E Sig δ)⁻¹ * (δᵀ * M E Sig * δ)) := by rw [Matrix.mul_assoc]
      _ = δ * ((L E Sig δ)⁻¹ * L E Sig δ) := by rfl
      _ = δ * (1 : Matrix β β ℝ) := by rw [L_inv_mul (E := E) (Sig := Sig) (δ := δ) hL]
      _ = δ := by rw [Matrix.mul_one]
  rw [h, sub_self]

lemma P_transpose_mul_M (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    (P E Sig δ)ᵀ * M E Sig = M E Sig * P E Sig δ := by
  have hLinv : ((L E Sig δ)⁻¹)ᵀ = (L E Sig δ)⁻¹ := inv_transpose_of_posDef hL
  unfold P
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, hLinv, M_transpose (E := E) (Sig := Sig) hE hSig]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]


noncomputable def xStar (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) : β → ℝ :=
  (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ c))

noncomputable def hHat (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) : α → ℝ :=
  c - δ *ᵥ xStar E Sig δ c

noncomputable def Tstat (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) : ℝ :=
  hHat E Sig δ c ⬝ᵥ (M E Sig *ᵥ hHat E Sig δ c)

noncomputable def Qmat (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) : Matrix α α ℝ :=
  M E Sig * P E Sig δ

lemma hHat_eq_Pc (hL : (L E Sig δ).PosDef) :
    hHat E Sig δ c = P E Sig δ *ᵥ c := by
  unfold hHat xStar
  unfold P
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma P_mul_P (hL : (L E Sig δ).PosDef) : P E Sig δ * P E Sig δ = P E Sig δ := by
  have h : P E Sig δ * (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) = 0 := by
    rw [show δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig =
      δ * ((L E Sig δ)⁻¹ * (δᵀ * M E Sig)) by simp only [Matrix.mul_assoc]]
    rw [← Matrix.mul_assoc, P_mul_delta (E := E) (Sig := Sig) (δ := δ) hL, Matrix.zero_mul]
  calc P E Sig δ * P E Sig δ
      = P E Sig δ * (1 - δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) := by rw [P]
    _ = P E Sig δ - P E Sig δ * (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
    _ = P E Sig δ - 0 := by rw [h]
    _ = P E Sig δ := by rw [sub_zero]

lemma M_P_symmetric (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    (M E Sig * P E Sig δ)ᵀ = M E Sig * P E Sig δ := by
  rw [Matrix.transpose_mul, M_transpose (E := E) (Sig := Sig) hE hSig]
  exact P_transpose_mul_M (E := E) (Sig := Sig) (δ := δ) hE hSig hL

lemma dot_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm]
  exact Matrix.dotProduct_transpose_mulVec Aᵀ y x

lemma dot_dot_mulVec_transpose (A : Matrix α α ℝ) (x y : α → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_comm, dot_mulVec_transpose, Matrix.transpose_transpose]

lemma Tstat_eq_c_Q_c (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    Tstat E Sig δ c = c ⬝ᵥ (Qmat E Sig δ *ᵥ c) := by
  have hQ := M_P_symmetric (E := E) (Sig := Sig) (δ := δ) hE hSig hL
  have hP2 := P_mul_P (E := E) (Sig := Sig) (δ := δ) hL
  unfold Tstat Qmat
  -- hHat ⬝ᵥ M*hHat = c ⬝ᵥ (M*P)*c
  calc hHat E Sig δ c ⬝ᵥ (M E Sig *ᵥ hHat E Sig δ c)
      = (P E Sig δ *ᵥ c) ⬝ᵥ (M E Sig *ᵥ (P E Sig δ *ᵥ c)) := by
        rw [hHat_eq_Pc (E := E) (Sig := Sig) (δ := δ) (c := c) hL]
    _ = c ⬝ᵥ ((P E Sig δ)ᵀ *ᵥ (M E Sig *ᵥ (P E Sig δ *ᵥ c))) := by
        rw [dot_mulVec_transpose]
    _ = c ⬝ᵥ (((P E Sig δ)ᵀ * M E Sig) *ᵥ (P E Sig δ *ᵥ c)) := by
        rw [Matrix.mulVec_mulVec]
    _ = c ⬝ᵥ ((M E Sig * P E Sig δ) *ᵥ (P E Sig δ *ᵥ c)) := by
        rw [P_transpose_mul_M (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
    _ = c ⬝ᵥ (M E Sig *ᵥ ((P E Sig δ * P E Sig δ) *ᵥ c)) := by
        have hv : (M E Sig * P E Sig δ) *ᵥ (P E Sig δ *ᵥ c)
            = M E Sig *ᵥ ((P E Sig δ * P E Sig δ) *ᵥ c) := by
          calc (M E Sig * P E Sig δ) *ᵥ (P E Sig δ *ᵥ c)
              = M E Sig *ᵥ (P E Sig δ *ᵥ (P E Sig δ *ᵥ c)) := by
                  rw [← Matrix.mulVec_mulVec]
            _ = M E Sig *ᵥ ((P E Sig δ * P E Sig δ) *ᵥ c) := by
                  exact congrArg (fun w => M E Sig *ᵥ w)
                    (Matrix.mulVec_mulVec c (P E Sig δ) (P E Sig δ))
        rw [hv]
    _ = c ⬝ᵥ (M E Sig *ᵥ (P E Sig δ *ᵥ c)) := by rw [hP2]
    _ = c ⬝ᵥ ((M E Sig * P E Sig δ) *ᵥ c) := by rw [Matrix.mulVec_mulVec]


lemma dot_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_comm]
  rw [dot_mulVec_transpose]
  rw [dotProduct_comm]

lemma dot_sum_mulVec {ι : Type*} [Fintype ι] (s : Finset ι)
    (A : ι → Matrix α α ℝ) (x y : α → ℝ) :
    x ⬝ᵥ ((∑ k ∈ s, A k) *ᵥ y) = ∑ k ∈ s, x ⬝ᵥ (A k *ᵥ y) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]

lemma M_dot_eq_sum (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (x : α → ℝ) :
    x ⬝ᵥ (M E Sig *ᵥ x) =
      ∑ k, (((E k)ᵀ *ᵥ x)) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x))) := by
  unfold M SigBarInv
  rw [dot_sum_mulVec]
  apply Finset.sum_congr rfl
  intro k hk
  calc x ⬝ᵥ ((E k * (Sig k)⁻¹ * (E k)ᵀ) *ᵥ x)
      = x ⬝ᵥ (E k *ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x)))) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (((E k)ᵀ *ᵥ x)) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x))) := by
        rw [dot_mulVec_left (E k)]

lemma M_posDef (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef) :
    (M E Sig).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact M_transpose (E := E) (Sig := Sig) hE hSig)
    ?_
  intro x hx
  change 0 < x ⬝ᵥ (M E Sig *ᵥ x)
  rw [M_dot_eq_sum (E := E) (Sig := Sig) hE hSig x]
  apply Finset.sum_pos'
  · intro k hk
    exact (hSig k).inv.posSemidef.dotProduct_mulVec_nonneg _
  · by_contra h
    push Not at h
    have hzero : ∀ k, (((E k)ᵀ *ᵥ x)) = 0 := by
      intro k
      have hle : (((E k)ᵀ *ᵥ x)) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x))) ≤ 0 :=
        h k (Finset.mem_univ k)
      have hnonneg : 0 ≤ (((E k)ᵀ *ᵥ x)) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x))) :=
        (hSig k).inv.posSemidef.dotProduct_mulVec_nonneg _
      have heq : (((E k)ᵀ *ᵥ x)) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x))) = 0 :=
        le_antisymm hle hnonneg
      by_contra hne
      have hpos : 0 < (((E k)ᵀ *ᵥ x)) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (((E k)ᵀ *ᵥ x))) :=
        (hSig k).inv.dotProduct_mulVec_pos hne
      linarith
    have hxzero : x = 0 := by
      calc x = ∑ k, E k *ᵥ (((E k)ᵀ *ᵥ x)) := (block_decomp_apply hE x).symm
        _ = 0 := by simp [hzero]
    exact hx hxzero

lemma M_posSemidef (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef) :
    (M E Sig).PosSemidef :=
  (M_posDef (E := E) (Sig := Sig) hE hSig).posSemidef


noncomputable def A (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (k : κ) : Matrix (Fin (d k)) β ℝ :=
  (E k)ᵀ * δ

noncomputable def hBlock (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : Fin (d k) → ℝ :=
  (E k)ᵀ *ᵥ hHat E Sig δ c

noncomputable def Smat (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (k : κ) : Matrix (Fin (d k)) (Fin (d k)) ℝ :=
  Sig k - A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ

lemma block_transpose_M_mul_delta (hE : BlockDecomp d E) (k : κ) :
    (E k)ᵀ * M E Sig * δ = (Sig k)⁻¹ * A E δ k := by
  unfold M A
  rw [← Matrix.mul_assoc, block_transpose_mul_SigBarInv hE k, Matrix.mul_assoc]

lemma delta_transpose_M_mul_block (hE : BlockDecomp d E) (k : κ) :
    δᵀ * M E Sig * E k = (A E δ k)ᵀ * (Sig k)⁻¹ := by
  have h := SigBarInv_mul_block (E := E) (Sig := Sig) hE k
  have h' : M E Sig * E k = E k * (Sig k)⁻¹ := h
  calc δᵀ * M E Sig * E k = δᵀ * (M E Sig * E k) := by rw [Matrix.mul_assoc]
    _ = δᵀ * (E k * (Sig k)⁻¹) := by rw [h']
    _ = (δᵀ * E k) * (Sig k)⁻¹ := by rw [← Matrix.mul_assoc]
    _ = (A E δ k)ᵀ * (Sig k)⁻¹ := by
        unfold A; rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma block_transpose_M_mul_block (hE : BlockDecomp d E) (k : κ) :
    (E k)ᵀ * M E Sig * E k = (Sig k)⁻¹ :=
  block_transpose_mul_SigBarInv_mul_block_self hE k

lemma P_transpose_mul_M_mul_P (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    (P E Sig δ)ᵀ * M E Sig * P E Sig δ = M E Sig * P E Sig δ := by
  rw [P_transpose_mul_M (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
  rw [Matrix.mul_assoc, P_mul_P (E := E) (Sig := Sig) (δ := δ) hL]

lemma Qmat_eq_P_transpose_M_P (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    Qmat E Sig δ = (P E Sig δ)ᵀ * M E Sig * P E Sig δ := by
  unfold Qmat
  exact (P_transpose_mul_M_mul_P (E := E) (Sig := Sig) (δ := δ) hE hSig hL).symm

lemma Qblock_eq_transpose_mul (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (E k)ᵀ * Qmat E Sig δ * E k =
      ((P E Sig δ * E k)ᵀ * M E Sig * (P E Sig δ * E k)) := by
  rw [Qmat_eq_P_transpose_M_P (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

lemma Qblock_posSemidef (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    ((E k)ᵀ * Qmat E Sig δ * E k).PosSemidef := by
  rw [Qblock_eq_transpose_mul (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  -- transpose vs conjTranspose for real
  have hM := M_posSemidef (E := E) (Sig := Sig) hE hSig
  have hB := hM.conjTranspose_mul_mul_same (P E Sig δ * E k)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB

lemma Qblock_eq_inv_mul_S_mul_inv (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (E k)ᵀ * Qmat E Sig δ * E k =
      (Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹ := by
  have hQ : Qmat E Sig δ = M E Sig - M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig := by
    unfold Qmat P
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  calc (E k)ᵀ * Qmat E Sig δ * E k
      = (E k)ᵀ * (M E Sig - M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * E k := by
        rw [hQ]
    _ = (E k)ᵀ * M E Sig * E k -
          ((E k)ᵀ * M E Sig * δ) * (L E Sig δ)⁻¹ * ((δᵀ * M E Sig) * E k) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (Sig k)⁻¹ - ((Sig k)⁻¹ * A E δ k) * (L E Sig δ)⁻¹ *
          ((A E δ k)ᵀ * (Sig k)⁻¹) := by
        rw [block_transpose_M_mul_block (E := E) (Sig := Sig) hE k]
        rw [block_transpose_M_mul_delta (E := E) (Sig := Sig) (δ := δ) hE k]
        rw [delta_transpose_M_mul_block (E := E) (Sig := Sig) (δ := δ) hE k]
    _ = (Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹ := by
        unfold Smat
        rw [Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv (Sig k)
          ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)]
        rw [Matrix.mul_one]

lemma Smat_eq_Sig_mul_Qblock_mul_Sig (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    Smat E Sig δ k = Sig k * ((E k)ᵀ * Qmat E Sig δ * E k) * Sig k := by
  rw [Qblock_eq_inv_mul_S_mul_inv (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  have hSigSig : Sig k * (Sig k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
  have hSigSig' : (Sig k)⁻¹ * Sig k = 1 :=
    Matrix.nonsing_inv_mul (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
  have hAssoc : Sig k * ((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) * Sig k
      = (Sig k * (Sig k)⁻¹) * Smat E Sig δ k * ((Sig k)⁻¹ * Sig k) := by
    simp only [Matrix.mul_assoc]
  rw [hAssoc, hSigSig, hSigSig', Matrix.one_mul, Matrix.mul_one]

lemma Smat_posSemidef (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (Smat E Sig δ k).PosSemidef := by
  rw [Smat_eq_Sig_mul_Qblock_mul_Sig (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  have hB := (Qblock_posSemidef (E := E) (Sig := Sig) (δ := δ) hE hSig hL k).conjTranspose_mul_mul_same
    (Sig k)
  have hSym : (Sig k)ᵀ = Sig k := by
    have h := (hSig k).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hSym] using hB


lemma exists_eq_mulVec_of_orthogonal_ker {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Matrix γ γ ℝ) (hA : A.PosSemidef) (hAsym : Aᵀ = A) (y : γ → ℝ)
    (hy : ∀ v : γ → ℝ, A *ᵥ v = 0 → y ⬝ᵥ v = 0) :
    ∃ w : γ → ℝ, A *ᵥ w = y := by
  let w : γ → ℝ := psInv A *ᵥ y
  let r : γ → ℝ := y - A *ᵥ w
  have hAcomm : A * psInv A = psInv A * A := psInv_comm A hA
  have hAmp : A * psInv A * A = A := psInv_mul_self_mul A hA
  have hAw : A *ᵥ w = (A * psInv A) *ᵥ y := by
    change A *ᵥ (psInv A *ᵥ y) = (A * psInv A) *ᵥ y
    rw [Matrix.mulVec_mulVec]
  have hA2 : A * (A * psInv A) = A := by
    rw [hAcomm]
    rw [← Matrix.mul_assoc]
    exact hAmp
  have hAr : A *ᵥ r = 0 := by
    change A *ᵥ (y - A *ᵥ w) = 0
    rw [Matrix.mulVec_sub, hAw]
    have : A *ᵥ ((A * psInv A) *ᵥ y) = (A * (A * psInv A)) *ᵥ y := by
      rw [Matrix.mulVec_mulVec]
    rw [this, hA2, sub_self]
  have hyr : y ⬝ᵥ r = 0 := hy r hAr
  have hwr : (A *ᵥ w) ⬝ᵥ r = 0 := by
    rw [dot_mulVec_transpose, hAsym, hAr, dotProduct_zero]
  have hrr : r ⬝ᵥ r = 0 := by
    have hr : r = y - A *ᵥ w := rfl
    calc r ⬝ᵥ r = r ⬝ᵥ (y - A *ᵥ w) := by rw [hr]
      _ = r ⬝ᵥ y - r ⬝ᵥ (A *ᵥ w) := by rw [dotProduct_sub]
      _ = y ⬝ᵥ r - (A *ᵥ w) ⬝ᵥ r := by
          rw [dotProduct_comm r y, dotProduct_comm r (A *ᵥ w)]
      _ = 0 := by rw [hyr, hwr, sub_self]
  have hr0 : r = 0 := dotProduct_self_eq_zero.mp hrr
  have hAwy : A *ᵥ w = y := by
    have : y - A *ᵥ w = 0 := hr0
    exact (sub_eq_zero.mp this).symm
  exact ⟨w, hAwy⟩


noncomputable def Qblock (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (k : κ) : Matrix (Fin (d k)) (Fin (d k)) ℝ :=
  (E k)ᵀ * Qmat E Sig δ * E k

lemma Qblock_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (Qblock E Sig δ k)ᵀ = Qblock E Sig δ k := by
  unfold Qblock
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQ : (Qmat E Sig δ)ᵀ = Qmat E Sig δ :=
    M_P_symmetric (E := E) (Sig := Sig) (δ := δ) hE hSig hL
  rw [hQ]
  simp only [Matrix.mul_assoc]

lemma Qblock_mulVec_eq_zero_imp_Qmat_block_eq_zero
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (v : Fin (d k) → ℝ)
    (hv : Qblock E Sig δ k *ᵥ v = 0) :
    Qmat E Sig δ *ᵥ ((E k) *ᵥ v) = 0 := by
  let z : α → ℝ := (P E Sig δ * E k) *ᵥ v
  have hz_eq : z = P E Sig δ *ᵥ ((E k) *ᵥ v) := by
    change (P E Sig δ * E k) *ᵥ v = P E Sig δ *ᵥ ((E k) *ᵥ v)
    rw [Matrix.mulVec_mulVec]
  have hquad : v ⬝ᵥ (Qblock E Sig δ k *ᵥ v) = z ⬝ᵥ (M E Sig *ᵥ z) := by
    unfold Qblock
    rw [Qblock_eq_transpose_mul (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
    change v ⬝ᵥ (((P E Sig δ * E k)ᵀ * M E Sig * (P E Sig δ * E k)) *ᵥ v) =
      z ⬝ᵥ (M E Sig *ᵥ z)
    have hzdef : z = (P E Sig δ * E k) *ᵥ v := rfl
    rw [hzdef]
    calc v ⬝ᵥ (((P E Sig δ * E k)ᵀ * M E Sig * (P E Sig δ * E k)) *ᵥ v)
        = v ⬝ᵥ ((P E Sig δ * E k)ᵀ *ᵥ (M E Sig *ᵥ ((P E Sig δ * E k) *ᵥ v))) := by
          have hmv : (((P E Sig δ * E k)ᵀ * M E Sig * (P E Sig δ * E k)) *ᵥ v) =
              (P E Sig δ * E k)ᵀ *ᵥ (M E Sig *ᵥ ((P E Sig δ * E k) *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          rw [hmv]
      _ = ((P E Sig δ * E k) *ᵥ v) ⬝ᵥ (M E Sig *ᵥ ((P E Sig δ * E k) *ᵥ v)) := by
          rw [dot_mulVec_left]
          simp only [Matrix.transpose_transpose]
  have hquad0 : v ⬝ᵥ (Qblock E Sig δ k *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  have hz_quad : z ⬝ᵥ (M E Sig *ᵥ z) = 0 := by rw [← hquad, hquad0]
  have hz0 : z = 0 := by
    by_contra hz
    have hpos := (M_posDef (E := E) (Sig := Sig) hE hSig).dotProduct_mulVec_pos hz
    change 0 < z ⬝ᵥ (M E Sig *ᵥ z) at hpos
    linarith
  have hPz : P E Sig δ *ᵥ ((E k) *ᵥ v) = 0 := by
    rw [← hz_eq, hz0]
  unfold Qmat
  change (M E Sig * P E Sig δ) *ᵥ ((E k) *ᵥ v) = 0
  rw [← Matrix.mulVec_mulVec, hPz, Matrix.mulVec_zero]

lemma hBlock_eq_block_Qmat_c (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (Sig k)⁻¹ *ᵥ hBlock E Sig δ c k = (E k)ᵀ *ᵥ (Qmat E Sig δ *ᵥ c) := by
  unfold hBlock
  rw [hHat_eq_Pc (E := E) (Sig := Sig) (δ := δ) (c := c) hL]
  calc (Sig k)⁻¹ *ᵥ ((E k)ᵀ *ᵥ (P E Sig δ *ᵥ c))
      = ((Sig k)⁻¹ * (E k)ᵀ) *ᵥ (P E Sig δ *ᵥ c) := by
        rw [Matrix.mulVec_mulVec]
    _ = ((E k)ᵀ * M E Sig) *ᵥ (P E Sig δ *ᵥ c) := by
        rw [← block_transpose_mul_SigBarInv (E := E) (Sig := Sig) hE k]
        rfl
    _ = (E k)ᵀ *ᵥ (M E Sig *ᵥ (P E Sig δ *ᵥ c)) := by
        rw [← Matrix.mulVec_mulVec]
    _ = (E k)ᵀ *ᵥ (Qmat E Sig δ *ᵥ c) := by
        have hmv : M E Sig *ᵥ (P E Sig δ *ᵥ c) = (M E Sig * P E Sig δ) *ᵥ c :=
          Matrix.mulVec_mulVec c (M E Sig) (P E Sig δ)
        rw [hmv]
        rfl

lemma Qblock_orthogonal_ker (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (v : Fin (d k) → ℝ)
    (hv : Qblock E Sig δ k *ᵥ v = 0) :
    ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) ⬝ᵥ v = 0 := by
  have hQ_block_zero :=
    Qblock_mulVec_eq_zero_imp_Qmat_block_eq_zero (E := E) (Sig := Sig) (δ := δ)
      hE hSig hL k v hv
  have hQmat_sym : (Qmat E Sig δ)ᵀ = Qmat E Sig δ :=
    M_P_symmetric (E := E) (Sig := Sig) (δ := δ) hE hSig hL
  rw [hBlock_eq_block_Qmat_c (E := E) (Sig := Sig) (δ := δ) c hE hSig hL k]
  calc ((E k)ᵀ *ᵥ (Qmat E Sig δ *ᵥ c)) ⬝ᵥ v
      = (Qmat E Sig δ *ᵥ c) ⬝ᵥ ((E k) *ᵥ v) := by
        have h := dot_mulVec_transpose ((E k)ᵀ) (Qmat E Sig δ *ᵥ c) v
        simpa [Matrix.transpose_transpose] using h
    _ = c ⬝ᵥ (Qmat E Sig δ *ᵥ ((E k) *ᵥ v)) := by
        rw [dot_mulVec_transpose, hQmat_sym]
    _ = 0 := by rw [hQ_block_zero, dotProduct_zero]

lemma Smat_range (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    ∃ z : Fin (d k) → ℝ, Smat E Sig δ k *ᵥ z = hBlock E Sig δ c k := by
  have hQsym := Qblock_transpose (E := E) (Sig := Sig) (δ := δ) hE hSig hL k
  have hQpsd := Qblock_posSemidef (E := E) (Sig := Sig) (δ := δ) hE hSig hL k
  obtain ⟨w, hw⟩ := exists_eq_mulVec_of_orthogonal_ker (Qblock E Sig δ k) hQpsd hQsym
    ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k)
    (fun v hv => Qblock_orthogonal_ker (E := E) (Sig := Sig) (δ := δ) c hE hSig hL k v hv)
  refine ⟨(Sig k)⁻¹ *ᵥ w, ?_⟩
  have hSigInv : Sig k * (Sig k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
  rw [Smat_eq_Sig_mul_Qblock_mul_Sig (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  change (Sig k * Qblock E Sig δ k * Sig k) *ᵥ ((Sig k)⁻¹ *ᵥ w) = hBlock E Sig δ c k
  calc (Sig k * Qblock E Sig δ k * Sig k) *ᵥ ((Sig k)⁻¹ *ᵥ w)
      = (Sig k * Qblock E Sig δ k) *ᵥ (Sig k *ᵥ ((Sig k)⁻¹ *ᵥ w)) :=
        (Matrix.mulVec_mulVec ((Sig k)⁻¹ *ᵥ w) (Sig k * Qblock E Sig δ k) (Sig k)).symm
    _ = Sig k *ᵥ (Qblock E Sig δ k *ᵥ (Sig k *ᵥ ((Sig k)⁻¹ *ᵥ w))) :=
        (Matrix.mulVec_mulVec (Sig k *ᵥ ((Sig k)⁻¹ *ᵥ w)) (Sig k) (Qblock E Sig δ k)).symm
    _ = Sig k *ᵥ (Qblock E Sig δ k *ᵥ w) := by
        have h1 : Sig k *ᵥ ((Sig k)⁻¹ *ᵥ w) = (Sig k * (Sig k)⁻¹) *ᵥ w := by
          rw [Matrix.mulVec_mulVec]
        rw [h1, hSigInv, Matrix.one_mulVec]
    _ = Sig k *ᵥ ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) := by rw [hw]
    _ = hBlock E Sig δ c k := by
        have h1 : Sig k *ᵥ ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) =
            (Sig k * (Sig k)⁻¹) *ᵥ hBlock E Sig δ c k := by
          rw [Matrix.mulVec_mulVec]
        rw [h1, hSigInv, Matrix.one_mulVec]


lemma dot_symm_gen {γ : Type*} [Fintype γ] {S : Matrix γ γ ℝ} (hS : Sᵀ = S) (x y : γ → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have h := Matrix.dotProduct_transpose_mulVec S x y
  rw [hS] at h
  exact h

lemma quad_sub_expand_gen {γ : Type*} [Fintype γ] {S : Matrix γ γ ℝ} (hS : Sᵀ = S)
    (w w0 : γ → ℝ) :
    (w - w0) ⬝ᵥ (S *ᵥ (w - w0)) =
      w ⬝ᵥ (S *ᵥ w) - 2 * (w ⬝ᵥ (S *ᵥ w0)) + w0 ⬝ᵥ (S *ᵥ w0) := by
  rw [Matrix.mulVec_sub, sub_dotProduct]
  rw [dotProduct_sub, dotProduct_sub]
  have hsymm : w0 ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ w0) := dot_symm_gen hS w0 w
  rw [hsymm]
  ring

lemma quad_pullback_gen {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (M : Matrix m m ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * M * A) *ᵥ x) := by
  rw [dot_mulVec_transpose]
  congr 1
  have h1 : Aᵀ *ᵥ (M *ᵥ (A *ᵥ x)) = (Aᵀ * M) *ᵥ (A *ᵥ x) :=
    Matrix.mulVec_mulVec (A *ᵥ x) Aᵀ M
  have h2 : (Aᵀ * M) *ᵥ (A *ᵥ x) = ((Aᵀ * M) * A) *ᵥ x :=
    Matrix.mulVec_mulVec x (Aᵀ * M) A
  rw [h1, h2]

lemma Qmat_eq_sub (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) :
    Qmat E Sig δ = M E Sig - M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig := by
  unfold Qmat P
  rw [Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

lemma residualQuad_eq (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (δ : Matrix α β ℝ) (v : α → ℝ) :
    v ⬝ᵥ (Qmat E Sig δ *ᵥ v) =
      v ⬝ᵥ (M E Sig *ᵥ v) -
        (δᵀ *ᵥ (M E Sig *ᵥ v)) ⬝ᵥ ((L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ v))) := by
  have hM : (M E Sig)ᵀ = M E Sig := M_transpose (E := E) (Sig := Sig) hE hSig
  rw [Qmat_eq_sub]
  rw [Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  -- v ⬝ᵥ ((M * δ * L⁻¹ * δᵀ * M) *ᵥ v) = b ⬝ᵥ L⁻¹ *ᵥ b
  have hMv : (M E Sig) *ᵥ v = M E Sig *ᵥ v := rfl
  let b : β → ℝ := δᵀ *ᵥ (M E Sig *ᵥ v)
  -- show M * δ * L⁻¹ * δᵀ * M *ᵥ v = M *ᵥ (δ *ᵥ (L⁻¹ *ᵥ b))
  have hvec : (M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) *ᵥ v =
      M E Sig *ᵥ (δ *ᵥ ((L E Sig δ)⁻¹ *ᵥ b)) := by
    unfold b
    simp only [← Matrix.mulVec_mulVec]
  rw [hvec]
  -- vᵀ M (δ (L⁻¹ b)) = bᵀ L⁻¹ b
  have hcross : v ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ ((L E Sig δ)⁻¹ *ᵥ b))) =
      (M E Sig *ᵥ v) ⬝ᵥ (δ *ᵥ ((L E Sig δ)⁻¹ *ᵥ b)) := by
    rw [dot_symm_gen hM v (δ *ᵥ ((L E Sig δ)⁻¹ *ᵥ b))]
    exact dotProduct_comm _ _
  rw [hcross]
  have hadj : (M E Sig *ᵥ v) ⬝ᵥ (δ *ᵥ ((L E Sig δ)⁻¹ *ᵥ b)) =
      (δᵀ *ᵥ (M E Sig *ᵥ v)) ⬝ᵥ ((L E Sig δ)⁻¹ *ᵥ b) :=
    dot_mulVec_left δ (M E Sig *ᵥ v) ((L E Sig δ)⁻¹ *ᵥ b)
  rw [hadj]

lemma weighted_ls_identity (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (v : α → ℝ) (x : β → ℝ) :
    (δ *ᵥ x - v) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x - v)) =
      v ⬝ᵥ (Qmat E Sig δ *ᵥ v) +
        (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ v))) ⬝ᵥ
          (L E Sig δ *ᵥ (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ v)))) := by
  have hM : (M E Sig)ᵀ = M E Sig := M_transpose (E := E) (Sig := Sig) hE hSig
  have hLsym : (L E Sig δ)ᵀ = L E Sig δ := L_transpose_of_posDef (δ := δ) hL
  have hLinv : (L E Sig δ) * (L E Sig δ)⁻¹ = 1 :=
    L_mul_inv (E := E) (Sig := Sig) (δ := δ) hL
  let b : β → ℝ := δᵀ *ᵥ (M E Sig *ᵥ v)
  let xv : β → ℝ := (L E Sig δ)⁻¹ *ᵥ b
  have hLxv : L E Sig δ *ᵥ xv = b := by
    change (L E Sig δ) *ᵥ ((L E Sig δ)⁻¹ *ᵥ b) = b
    have hmv : (L E Sig δ) *ᵥ ((L E Sig δ)⁻¹ *ᵥ b) = ((L E Sig δ) * (L E Sig δ)⁻¹) *ᵥ b :=
      Matrix.mulVec_mulVec b (L E Sig δ) ((L E Sig δ)⁻¹)
    rw [hmv, hLinv, Matrix.one_mulVec]
  -- expand LHS
  have hLHS : (δ *ᵥ x - v) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x - v)) =
      x ⬝ᵥ (L E Sig δ *ᵥ x) - 2 * (x ⬝ᵥ b) + v ⬝ᵥ (M E Sig *ᵥ v) := by
    rw [Matrix.mulVec_sub]
    -- use (δx - v) = (δx) + (-v)
    have h1 : (δ *ᵥ x - v) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x) - M E Sig *ᵥ v) =
        (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x)) -
        (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ v) -
        (v ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x)) - v ⬝ᵥ (M E Sig *ᵥ v)) := by
      rw [sub_dotProduct]
      rw [dotProduct_sub, dotProduct_sub]
    rw [h1]
    have hδ := quad_pullback_gen δ (M E Sig) x
    have hδ' : (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x)) = x ⬝ᵥ (L E Sig δ *ᵥ x) := by
      unfold L; exact hδ
    have hcross : (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ v) = x ⬝ᵥ b := by
      unfold b
      exact dot_mulVec_transpose δ x (M E Sig *ᵥ v)
    have hcross' : v ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x)) = x ⬝ᵥ b := by
      rw [dot_symm_gen hM v (δ *ᵥ x)]
      unfold b
      exact dot_mulVec_transpose δ x (M E Sig *ᵥ v)
    rw [hδ', hcross, hcross']
    ring
  -- expand RHS second term
  have hRHS2 : (x - xv) ⬝ᵥ (L E Sig δ *ᵥ (x - xv)) =
      x ⬝ᵥ (L E Sig δ *ᵥ x) - 2 * (x ⬝ᵥ b) + b ⬝ᵥ ((L E Sig δ)⁻¹ *ᵥ b) := by
    rw [quad_sub_expand_gen hLsym x xv]
    have hxLxv : x ⬝ᵥ (L E Sig δ *ᵥ xv) = x ⬝ᵥ b := by rw [hLxv]
    have hxvLxv : xv ⬝ᵥ (L E Sig δ *ᵥ xv) = b ⬝ᵥ ((L E Sig δ)⁻¹ *ᵥ b) := by
      rw [hLxv]
      change ((L E Sig δ)⁻¹ *ᵥ b) ⬝ᵥ b = b ⬝ᵥ ((L E Sig δ)⁻¹ *ᵥ b)
      rw [dotProduct_comm]
    rw [hxLxv, hxvLxv]
  have hres := residualQuad_eq (E := E) (Sig := Sig) hE hSig δ v
  change v ⬝ᵥ (Qmat E Sig δ *ᵥ v) =
      v ⬝ᵥ (M E Sig *ᵥ v) - b ⬝ᵥ ((L E Sig δ)⁻¹ *ᵥ b) at hres
  rw [hLHS, hRHS2, hres]
  ring


noncomputable def looObj (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) (x : β → ℝ) : ℝ :=
  ∑ l ∈ Finset.univ.erase k,
    (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c) ⬝ᵥ
      ((Sig l)⁻¹ *ᵥ (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c))

noncomputable def fullObj (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ)
    (x : β → ℝ) (Δ : Fin (d k) → ℝ) : ℝ :=
  (δ *ᵥ x + E k *ᵥ Δ - c) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x + E k *ᵥ Δ - c))

noncomputable def blockTerm (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ)
    (x : β → ℝ) (Δ : Fin (d k) → ℝ) : ℝ :=
  (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c) ⬝ᵥ
    ((Sig k)⁻¹ *ᵥ (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c))

lemma block_transpose_mul_delta_mulVec (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (l : κ) (x : β → ℝ) :
    (E l)ᵀ *ᵥ (δ *ᵥ x) = A E δ l *ᵥ x := by
  unfold A
  exact Matrix.mulVec_mulVec x ((E l)ᵀ) δ

lemma fullObj_eq_loo_add_block (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (k : κ) (x : β → ℝ) (Δ : Fin (d k) → ℝ) :
    fullObj E Sig δ c k x Δ = looObj E Sig δ c k x + blockTerm E Sig δ c k x Δ := by
  unfold fullObj
  rw [M_dot_eq_sum (E := E) (Sig := Sig) hE hSig (δ *ᵥ x + E k *ᵥ Δ - c)]
  -- rewrite each summand block
  let v : α → ℝ := δ *ᵥ x + E k *ᵥ Δ - c
  have hvblock : ∀ l : κ, (E l)ᵀ *ᵥ v =
      A E δ l *ᵥ x + ((E l)ᵀ *ᵥ (E k *ᵥ Δ)) - (E l)ᵀ *ᵥ c := by
    intro l
    change (E l)ᵀ *ᵥ (δ *ᵥ x + E k *ᵥ Δ - c) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, block_transpose_mul_delta_mulVec]
  have hsum : ∑ l : κ,
      ((E l)ᵀ *ᵥ v) ⬝ᵥ ((Sig l)⁻¹ *ᵥ ((E l)ᵀ *ᵥ v)) =
      (∑ l ∈ Finset.univ.erase k,
        (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c) ⬝ᵥ
          ((Sig l)⁻¹ *ᵥ (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c))) +
      (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c) ⬝ᵥ
        ((Sig k)⁻¹ *ᵥ (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c)) := by
    let F : κ → ℝ := fun l => ((E l)ᵀ *ᵥ v) ⬝ᵥ ((Sig l)⁻¹ *ᵥ ((E l)ᵀ *ᵥ v))
    calc ∑ l : κ, F l
        = ∑ l ∈ Finset.univ.erase k, F l + F k :=
          (Finset.sum_erase_add Finset.univ F (Finset.mem_univ k)).symm
      _ = (∑ l ∈ Finset.univ.erase k,
            (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c) ⬝ᵥ
              ((Sig l)⁻¹ *ᵥ (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c))) +
          (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c) ⬝ᵥ
            ((Sig k)⁻¹ *ᵥ (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c)) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro l hl
          have hlk : l ≠ k := by
            simpa using (Finset.mem_erase.mp hl).1
          have hzero : (E l)ᵀ *ᵥ (E k *ᵥ Δ) = 0 :=
            block_orth_apply hE l k hlk Δ
          change F l = _
          unfold F
          rw [hvblock l, hzero]
          simp only [add_zero]
        · change F k = _
          unfold F
          rw [hvblock k, block_self_apply hE k Δ]
  rw [hsum]
  unfold looObj blockTerm
  rfl


lemma inv_transpose_of_posDef_gen {γ : Type*} [Fintype γ] [DecidableEq γ]
    {A : Matrix γ γ ℝ} (hA : A.PosDef) : (A⁻¹)ᵀ = A⁻¹ := by
  have hAt : Aᵀ = A := by
    have h := hA.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hmul_t : (A⁻¹)ᵀ * A = 1 := by
    have h := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, hAt, Matrix.transpose_one] at h
    exact h
  calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * (1 : Matrix γ γ ℝ) := by rw [Matrix.mul_one]
    _ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [hmul]
    _ = ((A⁻¹)ᵀ * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix γ γ ℝ) * A⁻¹ := by rw [hmul_t]
    _ = A⁻¹ := by rw [Matrix.one_mul]

lemma block_quad_eq_S (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (Δ : Fin (d k) → ℝ) :
    (E k *ᵥ Δ) ⬝ᵥ (Qmat E Sig δ *ᵥ (E k *ᵥ Δ)) =
      ((Sig k)⁻¹ *ᵥ Δ) ⬝ᵥ (Smat E Sig δ k *ᵥ ((Sig k)⁻¹ *ᵥ Δ)) := by
  let w : Fin (d k) → ℝ := (Sig k)⁻¹ *ᵥ Δ
  have hSigSig : Sig k * (Sig k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
  have hSigSig' : (Sig k)⁻¹ * Sig k = 1 :=
    Matrix.nonsing_inv_mul (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
  have hSigSym : (Sig k)ᵀ = Sig k := by
    have h := (hSig k).isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hΔw : Sig k *ᵥ w = Δ := by
    change Sig k *ᵥ ((Sig k)⁻¹ *ᵥ Δ) = Δ
    have hmv := Matrix.mulVec_mulVec Δ (Sig k) ((Sig k)⁻¹)
    rw [hmv, hSigSig, Matrix.one_mulVec]
  have hinner : ((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) *ᵥ Δ = (Sig k)⁻¹ *ᵥ (Smat E Sig δ k *ᵥ w) := by
    rw [← hΔw]
    have h1 : ((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) *ᵥ (Sig k *ᵥ w) =
        (((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) * Sig k) *ᵥ w :=
      Matrix.mulVec_mulVec w ((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) (Sig k)
    rw [h1]
    have h2 : ((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) * Sig k = (Sig k)⁻¹ * Smat E Sig δ k := by
      simp only [Matrix.mul_assoc]
      rw [hSigSig', Matrix.mul_one]
    rw [h2]
    have h3 : ((Sig k)⁻¹ * Smat E Sig δ k) *ᵥ w = (Sig k)⁻¹ *ᵥ (Smat E Sig δ k *ᵥ w) :=
      (Matrix.mulVec_mulVec w ((Sig k)⁻¹) (Smat E Sig δ k)).symm
    exact h3
  calc (E k *ᵥ Δ) ⬝ᵥ (Qmat E Sig δ *ᵥ (E k *ᵥ Δ))
      = Δ ⬝ᵥ (((E k)ᵀ * Qmat E Sig δ * E k) *ᵥ Δ) := by
        exact quad_pullback_gen (E k) (Qmat E Sig δ) Δ
    _ = Δ ⬝ᵥ (((Sig k)⁻¹ * Smat E Sig δ k * (Sig k)⁻¹) *ᵥ Δ) := by
        rw [Qblock_eq_inv_mul_S_mul_inv (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
    _ = Δ ⬝ᵥ ((Sig k)⁻¹ *ᵥ (Smat E Sig δ k *ᵥ w)) := by rw [hinner]
    _ = (Sig k *ᵥ w) ⬝ᵥ ((Sig k)⁻¹ *ᵥ (Smat E Sig δ k *ᵥ w)) := by rw [hΔw]
    _ = w ⬝ᵥ ((Sig k)ᵀ *ᵥ ((Sig k)⁻¹ *ᵥ (Smat E Sig δ k *ᵥ w))) := by
        rw [dot_mulVec_transpose]
    _ = w ⬝ᵥ (Smat E Sig δ k *ᵥ w) := by
        rw [hSigSym]
        have hSigMul : Sig k *ᵥ ((Sig k)⁻¹ *ᵥ (Smat E Sig δ k *ᵥ w)) =
            (Sig k * (Sig k)⁻¹) *ᵥ (Smat E Sig δ k *ᵥ w) :=
          Matrix.mulVec_mulVec (Smat E Sig δ k *ᵥ w) (Sig k) ((Sig k)⁻¹)
        rw [hSigMul, hSigSig, Matrix.one_mulVec]


noncomputable def R (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) (Δ : Fin (d k) → ℝ) : ℝ :=
  (c - E k *ᵥ Δ) ⬝ᵥ (Qmat E Sig δ *ᵥ (c - E k *ᵥ Δ))

lemma cross_quad_eq_hBlock (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (Δ : Fin (d k) → ℝ) :
    c ⬝ᵥ (Qmat E Sig δ *ᵥ (E k *ᵥ Δ)) =
      hBlock E Sig δ c k ⬝ᵥ ((Sig k)⁻¹ *ᵥ Δ) := by
  have hQ : (Qmat E Sig δ)ᵀ = Qmat E Sig δ :=
    M_P_symmetric (E := E) (Sig := Sig) (δ := δ) hE hSig hL
  have hSigInvSym : ((Sig k)⁻¹)ᵀ = (Sig k)⁻¹ := inv_transpose_of_posDef_gen (hSig k)
  calc c ⬝ᵥ (Qmat E Sig δ *ᵥ (E k *ᵥ Δ))
      = (Qmat E Sig δ *ᵥ c) ⬝ᵥ (E k *ᵥ Δ) := by
        rw [dot_symm_gen hQ c (E k *ᵥ Δ)]
        rw [dotProduct_comm]
    _ = Δ ⬝ᵥ ((E k)ᵀ *ᵥ (Qmat E Sig δ *ᵥ c)) := by
        rw [dotProduct_comm]
        exact dot_mulVec_transpose (E k) Δ (Qmat E Sig δ *ᵥ c)
    _ = Δ ⬝ᵥ ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) := by
        rw [← hBlock_eq_block_Qmat_c (E := E) (Sig := Sig) (δ := δ) c hE hSig hL k]
    _ = ((Sig k)⁻¹ *ᵥ Δ) ⬝ᵥ hBlock E Sig δ c k := by
        have h := dot_mulVec_transpose ((Sig k)⁻¹) Δ (hBlock E Sig δ c k)
        rw [hSigInvSym] at h
        exact h.symm
    _ = hBlock E Sig δ c k ⬝ᵥ ((Sig k)⁻¹ *ᵥ Δ) := by
        rw [dotProduct_comm]

lemma R_eq_quad_form (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (Δ : Fin (d k) → ℝ) :
    R E Sig δ c k Δ = Tstat E Sig δ c +
      ((Sig k)⁻¹ *ᵥ Δ) ⬝ᵥ (Smat E Sig δ k *ᵥ ((Sig k)⁻¹ *ᵥ Δ)) -
      2 * (hBlock E Sig δ c k ⬝ᵥ ((Sig k)⁻¹ *ᵥ Δ)) := by
  have hQ : (Qmat E Sig δ)ᵀ = Qmat E Sig δ :=
    M_P_symmetric (E := E) (Sig := Sig) (δ := δ) hE hSig hL
  unfold R
  rw [quad_sub_expand_gen hQ c (E k *ᵥ Δ)]
  rw [Tstat_eq_c_Q_c (E := E) (Sig := Sig) (δ := δ) c hE hSig hL]
  rw [cross_quad_eq_hBlock (E := E) (Sig := Sig) (δ := δ) c hE hSig hL k Δ]
  rw [block_quad_eq_S (E := E) (Sig := Sig) (δ := δ) hE hSig hL k Δ]
  ring


lemma psInv_mulVec_eq_of_mem_range {γ : Type*} [Fintype γ] [DecidableEq γ]
    (S : Matrix γ γ ℝ) (hS : S.PosSemidef) (h : γ → ℝ)
    (hle : ∃ w0 : γ → ℝ, S *ᵥ w0 = h) :
    S *ᵥ (psInv S *ᵥ h) = h := by
  obtain ⟨v, hv⟩ := hle
  rw [← hv]
  have hcomm : S * psInv S = psInv S * S := psInv_comm S hS
  have hmp : S * psInv S * S = S := psInv_mul_self_mul S hS
  have h2 : S * (psInv S * S) = S := by
    rw [← Matrix.mul_assoc]
    exact hmp
  calc S *ᵥ (psInv S *ᵥ (S *ᵥ v))
      = S *ᵥ ((psInv S * S) *ᵥ v) := by
        have hmv := Matrix.mulVec_mulVec v (psInv S) S
        rw [← hmv]
    _ = (S * (psInv S * S)) *ᵥ v := by
        have hmv := Matrix.mulVec_mulVec v S (psInv S * S)
        rw [hmv]
    _ = S *ᵥ v := by rw [h2]

lemma quad_psd_min_lower {γ : Type*} [Fintype γ] [DecidableEq γ]
    (S : Matrix γ γ ℝ) (hS : S.PosSemidef) (h : γ → ℝ)
    (hle : ∃ w0 : γ → ℝ, S *ᵥ w0 = h) (w : γ → ℝ) :
    -(h ⬝ᵥ (psInv S *ᵥ h)) ≤ w ⬝ᵥ (S *ᵥ w) - 2 * (h ⬝ᵥ w) := by
  have hSsym : Sᵀ = S := by
    have hh := hS.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  let wstar : γ → ℝ := psInv S *ᵥ h
  have hstar : S *ᵥ wstar = h := psInv_mulVec_eq_of_mem_range S hS h hle
  have hquadstar : wstar ⬝ᵥ (S *ᵥ wstar) = h ⬝ᵥ wstar := by
    rw [hstar, dotProduct_comm]
  have hexp := quad_sub_expand_gen hSsym w wstar
  rw [hquadstar, hstar] at hexp
  -- hexp: (w-wstar)ᵀ S(w-wstar) = wᵀSw - 2*(wᵀ h) + hᵀwstar
  have hwcomm : w ⬝ᵥ h = h ⬝ᵥ w := dotProduct_comm w h
  rw [hwcomm] at hexp
  have hnonneg : 0 ≤ (w - wstar) ⬝ᵥ (S *ᵥ (w - wstar)) :=
    hS.dotProduct_mulVec_nonneg (w - wstar)
  -- h ⬝ᵥ wstar = h ⬝ᵥ psInv S h
  have hrewrite : w ⬝ᵥ (S *ᵥ w) - 2 * (h ⬝ᵥ w) =
      (w - wstar) ⬝ᵥ (S *ᵥ (w - wstar)) - (h ⬝ᵥ (psInv S *ᵥ h)) := by
    change w ⬝ᵥ (S *ᵥ w) - 2 * (h ⬝ᵥ w) =
      (w - wstar) ⬝ᵥ (S *ᵥ (w - wstar)) - h ⬝ᵥ wstar
    rw [hexp]; ring
  rw [hrewrite]
  linarith

lemma quad_psd_min_attained {γ : Type*} [Fintype γ] [DecidableEq γ]
    (S : Matrix γ γ ℝ) (hS : S.PosSemidef) (h : γ → ℝ)
    (hle : ∃ w0 : γ → ℝ, S *ᵥ w0 = h) :
    let wstar : γ → ℝ := psInv S *ᵥ h
    wstar ⬝ᵥ (S *ᵥ wstar) - 2 * (h ⬝ᵥ wstar) = -(h ⬝ᵥ (psInv S *ᵥ h)) := by
  intro wstar
  have hstar : S *ᵥ wstar = h := psInv_mulVec_eq_of_mem_range S hS h hle
  have hquad : wstar ⬝ᵥ (S *ᵥ wstar) = h ⬝ᵥ wstar := by
    rw [hstar, dotProduct_comm]
  have hcomm : h ⬝ᵥ wstar = h ⬝ᵥ (psInv S *ᵥ h) := rfl
  rw [hquad, hcomm]
  ring


lemma fullObj_eq_R_add (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (x : β → ℝ) (Δ : Fin (d k) → ℝ) :
    fullObj E Sig δ c k x Δ = R E Sig δ c k Δ +
      (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ (c - E k *ᵥ Δ)))) ⬝ᵥ
        (L E Sig δ *ᵥ (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ (c - E k *ᵥ Δ))))) := by
  unfold fullObj R
  have hv : δ *ᵥ x - (c - E k *ᵥ Δ) = δ *ᵥ x + E k *ᵥ Δ - c := by
    abel
  rw [← hv]
  exact weighted_ls_identity (E := E) (Sig := Sig) (δ := δ) hE hSig hL (c - E k *ᵥ Δ) x

lemma fullObj_ge_R (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (x : β → ℝ) (Δ : Fin (d k) → ℝ) :
    R E Sig δ c k Δ ≤ fullObj E Sig δ c k x Δ := by
  rw [fullObj_eq_R_add (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x Δ]
  have hnonneg : 0 ≤ (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ (c - E k *ᵥ Δ)))) ⬝ᵥ
      (L E Sig δ *ᵥ (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ (c - E k *ᵥ Δ))))) := by
    have := hL.posSemidef.dotProduct_mulVec_nonneg
      (x - (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ (c - E k *ᵥ Δ))))
    change 0 ≤ _ at this
    exact this
  linarith

lemma blockTerm_nonneg (hSig : ∀ k, (Sig k).PosDef) (k : κ) (x : β → ℝ)
    (Δ : Fin (d k) → ℝ) :
    0 ≤ blockTerm E Sig δ c k x Δ := by
  unfold blockTerm
  have h := (hSig k).inv.posSemidef.dotProduct_mulVec_nonneg
    (A E δ k *ᵥ x + Δ - (E k)ᵀ *ᵥ c)
  change 0 ≤ _ at h
  exact h

lemma looObj_eq_fullObj_zero_block (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (k : κ) (x : β → ℝ) :
    looObj E Sig δ c k x = fullObj E Sig δ c k x ((E k)ᵀ *ᵥ c - A E δ k *ᵥ x) := by
  have h := fullObj_eq_loo_add_block (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig k x
    ((E k)ᵀ *ᵥ c - A E δ k *ᵥ x)
  have hzero : blockTerm E Sig δ c k x ((E k)ᵀ *ᵥ c - A E δ k *ᵥ x) = 0 := by
    unfold blockTerm
    have hvec : A E δ k *ᵥ x + ((E k)ᵀ *ᵥ c - A E δ k *ᵥ x) - (E k)ᵀ *ᵥ c = 0 := by
      abel
    rw [hvec]
    simp
  rw [h, hzero, add_zero]


noncomputable def deltaEStat (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  hBlock E Sig δ c k ⬝ᵥ (psInv (Smat E Sig δ k) *ᵥ hBlock E Sig δ c k)

noncomputable def Tremoved (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  sInf (Set.range (looObj E Sig δ c k))

lemma part1_lower_bound (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (x : β → ℝ) :
    Tstat E Sig δ c - deltaEStat E Sig δ c k ≤ looObj E Sig δ c k x := by
  rw [looObj_eq_fullObj_zero_block (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig k x]
  let Δ0 : Fin (d k) → ℝ := (E k)ᵀ *ᵥ c - A E δ k *ᵥ x
  have h1 : R E Sig δ c k Δ0 ≤ fullObj E Sig δ c k x Δ0 :=
    fullObj_ge_R (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x Δ0
  have h2 : Tstat E Sig δ c - deltaEStat E Sig δ c k ≤ R E Sig δ c k Δ0 := by
    rw [R_eq_quad_form (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k Δ0]
    let w : Fin (d k) → ℝ := (Sig k)⁻¹ *ᵥ Δ0
    have hmin := quad_psd_min_lower (Smat E Sig δ k)
      (Smat_posSemidef (E := E) (Sig := Sig) (δ := δ) hE hSig hL k)
      (hBlock E Sig δ c k)
      (Smat_range (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k) w
    unfold deltaEStat
    change Tstat E Sig δ c - (hBlock E Sig δ c k ⬝ᵥ
      (psInv (Smat E Sig δ k) *ᵥ hBlock E Sig δ c k)) ≤
      Tstat E Sig δ c + w ⬝ᵥ (Smat E Sig δ k *ᵥ w) -
        2 * (hBlock E Sig δ c k ⬝ᵥ w)
    linarith
  linarith

lemma part1_attained (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    ∃ x0 : β → ℝ, looObj E Sig δ c k x0 = Tstat E Sig δ c - deltaEStat E Sig δ c k := by
  let wstar : Fin (d k) → ℝ := psInv (Smat E Sig δ k) *ᵥ hBlock E Sig δ c k
  let Δstar : Fin (d k) → ℝ := Sig k *ᵥ wstar
  have hSigSig : Sig k * (Sig k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
  have hw : (Sig k)⁻¹ *ᵥ Δstar = wstar := by
    change (Sig k)⁻¹ *ᵥ (Sig k *ᵥ wstar) = wstar
    have hmv := Matrix.mulVec_mulVec wstar ((Sig k)⁻¹) (Sig k)
    rw [hmv]
    have hinner := Matrix.nonsing_inv_mul (Sig k)
      ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
    rw [hinner, Matrix.one_mulVec]
  have hRstar : R E Sig δ c k Δstar = Tstat E Sig δ c - deltaEStat E Sig δ c k := by
    rw [R_eq_quad_form (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k Δstar]
    rw [hw]
    have hatt := quad_psd_min_attained (Smat E Sig δ k)
      (Smat_posSemidef (E := E) (Sig := Sig) (δ := δ) hE hSig hL k)
      (hBlock E Sig δ c k)
      (Smat_range (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k)
    unfold deltaEStat
    change Tstat E Sig δ c + wstar ⬝ᵥ (Smat E Sig δ k *ᵥ wstar) -
      2 * (hBlock E Sig δ c k ⬝ᵥ wstar) = _
    have hatt' : wstar ⬝ᵥ (Smat E Sig δ k *ᵥ wstar) -
        2 * (hBlock E Sig δ c k ⬝ᵥ wstar) =
        -(hBlock E Sig δ c k ⬝ᵥ (psInv (Smat E Sig δ k) *ᵥ hBlock E Sig δ c k)) := by
      simpa [wstar] using hatt
    linarith
  let v : α → ℝ := c - E k *ᵥ Δstar
  let x0 : β → ℝ := (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ v))
  refine ⟨x0, ?_⟩
  have hfull : fullObj E Sig δ c k x0 Δstar = R E Sig δ c k Δstar := by
    have h := fullObj_eq_R_add (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x0 Δstar
    have hx0 : x0 = (L E Sig δ)⁻¹ *ᵥ (δᵀ *ᵥ (M E Sig *ᵥ (c - E k *ᵥ Δstar))) := rfl
    rw [h, hx0]
    simp
  have hle : looObj E Sig δ c k x0 ≤ fullObj E Sig δ c k x0 Δstar := by
    have h := fullObj_eq_loo_add_block (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig k x0 Δstar
    have hnonneg := blockTerm_nonneg (E := E) (Sig := Sig) (δ := δ) (c := c) hSig k x0 Δstar
    linarith
  have hge := part1_lower_bound (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x0
  linarith

lemma Tremoved_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    Tremoved E Sig δ c k = Tstat E Sig δ c - deltaEStat E Sig δ c k := by
  let V : ℝ := Tstat E Sig δ c - deltaEStat E Sig δ c k
  have hVle : ∀ x : β → ℝ, V ≤ looObj E Sig δ c k x :=
    part1_lower_bound (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  have hbdd : BddBelow (Set.range (looObj E Sig δ c k)) := by
    refine ⟨V, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hVle x
  obtain ⟨x0, hx0⟩ := part1_attained (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  have h1 : Tremoved E Sig δ c k ≤ V := by
    unfold Tremoved
    have hmem : looObj E Sig δ c k x0 ∈ Set.range (looObj E Sig δ c k) := ⟨x0, rfl⟩
    have hle := csInf_le hbdd hmem
    rwa [hx0] at hle
  have h2 : V ≤ Tremoved E Sig δ c k := by
    unfold Tremoved
    exact le_csInf (s := Set.range (looObj E Sig δ c k)) ⟨looObj E Sig δ c k x0, ⟨x0, rfl⟩⟩
      (by rintro _ ⟨x, rfl⟩; exact hVle x)
  exact le_antisymm h1 h2

lemma part1_deltaE_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    Tstat E Sig δ c - Tremoved E Sig δ c k = deltaEStat E Sig δ c k := by
  rw [Tremoved_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
  ring

lemma Tremoved_attained (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    ∃ x0 : β → ℝ, looObj E Sig δ c k x0 = Tremoved E Sig δ c k := by
  obtain ⟨x0, hx0⟩ := part1_attained (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  refine ⟨x0, ?_⟩
  rw [hx0, Tremoved_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]

lemma deltaE_eq_inv_of_posDef (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (hS : (Smat E Sig δ k).PosDef) :
    deltaEStat E Sig δ c k =
      hBlock E Sig δ c k ⬝ᵥ ((Smat E Sig δ k)⁻¹ *ᵥ hBlock E Sig δ c k) := by
  unfold deltaEStat
  rw [psInv_eq_inv (Smat E Sig δ k) hS]

lemma hBlock_eq_zero_of_Smat_eq_zero (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (hS0 : Smat E Sig δ k = 0) :
    hBlock E Sig δ c k = 0 := by
  obtain ⟨z, hz⟩ := Smat_range (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  rw [← hz, hS0, Matrix.zero_mulVec]

lemma deltaE_eq_zero_of_Smat_eq_zero (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (hS0 : Smat E Sig δ k = 0) :
    deltaEStat E Sig δ c k = 0 := by
  unfold deltaEStat
  rw [hBlock_eq_zero_of_Smat_eq_zero (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k hS0]
  simp


lemma obs_hBlock_eq (hE : BlockDecomp d E) (k : κ) (Q : Matrix β (Fin (d k)) ℝ)
    (xhat : β → ℝ) (hA : A E δ k = Qᵀ) (hc : (E k)ᵀ *ᵥ c = Qᵀ *ᵥ xhat) :
    hBlock E Sig δ c k = Qᵀ *ᵥ (xhat - xStar E Sig δ c) := by
  unfold hBlock hHat
  rw [Matrix.mulVec_sub]
  have h1 : (E k)ᵀ *ᵥ (δ *ᵥ xStar E Sig δ c) = A E δ k *ᵥ xStar E Sig δ c := by
    unfold A
    exact Matrix.mulVec_mulVec (xStar E Sig δ c) ((E k)ᵀ) δ
  rw [h1, hA, hc]
  rw [Matrix.mulVec_sub]

lemma obs_Smat_eq (k : κ) (Q : Matrix β (Fin (d k)) ℝ)
    (hA : A E δ k = Qᵀ) :
    Smat E Sig δ k = Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q := by
  unfold Smat
  rw [hA, Matrix.transpose_transpose]

lemma deltaE_obs_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (Q : Matrix β (Fin (d k)) ℝ)
    (xhat : β → ℝ) (hA : A E δ k = Qᵀ) (hc : (E k)ᵀ *ᵥ c = Qᵀ *ᵥ xhat) :
    deltaEStat E Sig δ c k =
      (Qᵀ *ᵥ (xhat - xStar E Sig δ c)) ⬝ᵥ
        (psInv (Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q) *ᵥ
          (Qᵀ *ᵥ (xhat - xStar E Sig δ c))) := by
  unfold deltaEStat
  rw [obs_hBlock_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE k Q xhat hA hc]
  rw [obs_Smat_eq (E := E) (Sig := Sig) (δ := δ) k Q hA]

lemma deltaE_obs_eq_inv (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (Q : Matrix β (Fin (d k)) ℝ)
    (xhat : β → ℝ) (hA : A E δ k = Qᵀ) (hc : (E k)ᵀ *ᵥ c = Qᵀ *ᵥ xhat)
    (hS : (Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q).PosDef) :
    deltaEStat E Sig δ c k =
      (Qᵀ *ᵥ (xhat - xStar E Sig δ c)) ⬝ᵥ
        ((Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q)⁻¹ *ᵥ
          (Qᵀ *ᵥ (xhat - xStar E Sig δ c))) := by
  rw [deltaE_obs_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k Q xhat hA hc]
  rw [psInv_eq_inv (Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q) hS]


lemma R_zero_eq_Tstat (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    R E Sig δ c k 0 = Tstat E Sig δ c := by
  rw [R_eq_quad_form (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k 0]
  simp

lemma fullObj_zero_eq_Tstat_add (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (x : β → ℝ) :
    fullObj E Sig δ c k x 0 = Tstat E Sig δ c +
      (x - xStar E Sig δ c) ⬝ᵥ (L E Sig δ *ᵥ (x - xStar E Sig δ c)) := by
  rw [fullObj_eq_R_add (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x 0]
  have hv : c - E k *ᵥ (0 : Fin (d k) → ℝ) = c := by simp
  rw [hv, R_zero_eq_Tstat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
  unfold xStar
  rfl

lemma Tstat_le_fullObj_zero (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (x : β → ℝ) :
    Tstat E Sig δ c ≤ fullObj E Sig δ c k x 0 := by
  rw [fullObj_zero_eq_Tstat_add (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x]
  have hnonneg : 0 ≤ (x - xStar E Sig δ c) ⬝ᵥ (L E Sig δ *ᵥ (x - xStar E Sig δ c)) := by
    have h := hL.posSemidef.dotProduct_mulVec_nonneg (x - xStar E Sig δ c)
    change 0 ≤ _ at h
    exact h
  linarith

lemma fullObj_zero_attained_Tstat (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    fullObj E Sig δ c k (xStar E Sig δ c) 0 = Tstat E Sig δ c := by
  rw [fullObj_zero_eq_Tstat_add (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
    (xStar E Sig δ c)]
  simp

lemma Tremoved_le_fullObj (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (x : β → ℝ) (Δ : Fin (d k) → ℝ) :
    Tremoved E Sig δ c k ≤ fullObj E Sig δ c k x Δ := by
  have hlow := part1_lower_bound (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x
  have hsplit := fullObj_eq_loo_add_block (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig k x Δ
  have hnonneg := blockTerm_nonneg (E := E) (Sig := Sig) (δ := δ) (c := c) hSig k x Δ
  rw [Tremoved_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
  linarith

lemma fullObj_attained_Tremoved (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    ∃ p : (β → ℝ) × (Fin (d k) → ℝ),
      fullObj E Sig δ c k p.1 p.2 = Tremoved E Sig δ c k := by
  obtain ⟨x0, hx0⟩ := Tremoved_attained (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  refine ⟨(x0, (E k)ᵀ *ᵥ c - A E δ k *ᵥ x0), ?_⟩
  rw [← looObj_eq_fullObj_zero_block (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig k x0]
  exact hx0

lemma sSup_exp_range_eq {X : Type*} (f : X → ℝ) (hmax : ∃ x0, ∀ x, f x ≤ f x0) :
    sSup (Set.range (fun x => Real.exp (f x))) = Real.exp (sSup (Set.range f)) := by
  obtain ⟨x0, hx0⟩ := hmax
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨f x0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hx0 x
  have hsup : sSup (Set.range f) = f x0 := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨f x0, ⟨x0, rfl⟩⟩
      · rintro _ ⟨x, rfl⟩
        exact hx0 x
    · exact le_csSup hbdd ⟨x0, rfl⟩
  rw [hsup]
  have hbdd_exp : BddAbove (Set.range (fun x => Real.exp (f x))) := by
    refine ⟨Real.exp (f x0), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Real.exp_le_exp.mpr (hx0 x)
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Real.exp (f x0), ⟨x0, rfl⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact Real.exp_le_exp.mpr (hx0 x)
  · exact le_csSup hbdd_exp ⟨x0, rfl⟩

noncomputable def gaussConst (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ) : ℝ :=
  - ((Fintype.card α : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / 2) * Real.log (Matrix.det (SigBar E Sig))

noncomputable def logLikH1 (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ)
    (x : β → ℝ) (Δ : Fin (d k) → ℝ) : ℝ :=
  gaussConst E Sig - (1 / 2) * fullObj E Sig δ c k x Δ

noncomputable def logLikH0 (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) (x : β → ℝ) : ℝ :=
  gaussConst E Sig - (1 / 2) * fullObj E Sig δ c k x 0

noncomputable def supLogLikH1 (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  sSup (Set.range (fun p : (β → ℝ) × (Fin (d k) → ℝ) =>
    logLikH1 E Sig δ c k p.1 p.2))

noncomputable def supLogLikH0 (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  sSup (Set.range (fun x : β → ℝ => logLikH0 E Sig δ c k x))

noncomputable def supLikelihoodH1 (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  sSup (Set.range (fun p : (β → ℝ) × (Fin (d k) → ℝ) =>
    Real.exp (logLikH1 E Sig δ c k p.1 p.2)))

noncomputable def supLikelihoodH0 (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  sSup (Set.range (fun x : β → ℝ => Real.exp (logLikH0 E Sig δ c k x)))

lemma supLogLikH0_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    supLogLikH0 E Sig δ c k = gaussConst E Sig - (1 / 2) * Tstat E Sig δ c := by
  unfold supLogLikH0
  have hmax : ∃ x0 : β → ℝ, ∀ x : β → ℝ,
      logLikH0 E Sig δ c k x ≤ logLikH0 E Sig δ c k x0 := by
    refine ⟨xStar E Sig δ c, ?_⟩
    intro x
    unfold logLikH0
    have hle := Tstat_le_fullObj_zero (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x
    have heq := fullObj_zero_attained_Tstat (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k
    rw [heq]
    linarith
  obtain ⟨x0, hx0⟩ := hmax
  have hbdd : BddAbove (Set.range (logLikH0 E Sig δ c k)) := by
    refine ⟨logLikH0 E Sig δ c k x0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hx0 x
  have hsup : sSup (Set.range (logLikH0 E Sig δ c k)) = logLikH0 E Sig δ c k x0 := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨logLikH0 E Sig δ c k x0, ⟨x0, rfl⟩⟩
      · rintro _ ⟨x, rfl⟩
        exact hx0 x
    · exact le_csSup hbdd ⟨x0, rfl⟩
  rw [hsup]
  have hle0 := Tstat_le_fullObj_zero (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x0
  have hle_eq : fullObj E Sig δ c k x0 0 ≤ Tstat E Sig δ c := by
    have hcomp := hx0 (xStar E Sig δ c)
    have hxs := fullObj_zero_attained_Tstat (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k
    unfold logLikH0 at hcomp
    rw [hxs] at hcomp
    linarith
  have hfeq : fullObj E Sig δ c k x0 0 = Tstat E Sig δ c := le_antisymm hle_eq hle0
  unfold logLikH0
  rw [hfeq]

lemma supLogLikH1_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    supLogLikH1 E Sig δ c k = gaussConst E Sig - (1 / 2) * Tremoved E Sig δ c k := by
  unfold supLogLikH1
  have hmax : ∃ p0 : (β → ℝ) × (Fin (d k) → ℝ),
      ∀ p : (β → ℝ) × (Fin (d k) → ℝ),
        logLikH1 E Sig δ c k p.1 p.2 ≤ logLikH1 E Sig δ c k p0.1 p0.2 := by
    obtain ⟨p0, hp0⟩ := fullObj_attained_Tremoved (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k
    refine ⟨p0, ?_⟩
    intro p
    unfold logLikH1
    have hle := Tremoved_le_fullObj (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k p.1 p.2
    rw [hp0]
    linarith
  obtain ⟨p0, hp0⟩ := hmax
  have hbdd : BddAbove (Set.range (fun p : (β → ℝ) × (Fin (d k) → ℝ) =>
      logLikH1 E Sig δ c k p.1 p.2)) := by
    refine ⟨logLikH1 E Sig δ c k p0.1 p0.2, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hp0 p
  have hsup : sSup (Set.range (fun p : (β → ℝ) × (Fin (d k) → ℝ) =>
      logLikH1 E Sig δ c k p.1 p.2)) = logLikH1 E Sig δ c k p0.1 p0.2 := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨logLikH1 E Sig δ c k p0.1 p0.2, ⟨p0, rfl⟩⟩
      · rintro _ ⟨p, rfl⟩
        exact hp0 p
    · exact le_csSup hbdd ⟨p0, rfl⟩
  rw [hsup]
  have hle0 := Tremoved_le_fullObj (E := E) (Sig := Sig) (δ := δ) (c := c)
    hE hSig hL k p0.1 p0.2
  have hle_eq : fullObj E Sig δ c k p0.1 p0.2 ≤ Tremoved E Sig δ c k := by
    obtain ⟨pt, hpt⟩ := fullObj_attained_Tremoved (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k
    have hcomp := hp0 pt
    unfold logLikH1 at hcomp
    rw [hpt] at hcomp
    linarith
  have hfeq : fullObj E Sig δ c k p0.1 p0.2 = Tremoved E Sig δ c k :=
    le_antisymm hle_eq hle0
  unfold logLikH1
  rw [hfeq]

lemma supLikelihoodH0_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    supLikelihoodH0 E Sig δ c k =
      Real.exp (gaussConst E Sig - (1 / 2) * Tstat E Sig δ c) := by
  unfold supLikelihoodH0
  have hmax : ∃ x0 : β → ℝ, ∀ x : β → ℝ,
      logLikH0 E Sig δ c k x ≤ logLikH0 E Sig δ c k x0 := by
    refine ⟨xStar E Sig δ c, ?_⟩
    intro x
    unfold logLikH0
    have hle := Tstat_le_fullObj_zero (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x
    have heq := fullObj_zero_attained_Tstat (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k
    rw [heq]
    linarith
  rw [sSup_exp_range_eq (logLikH0 E Sig δ c k) hmax]
  change Real.exp (supLogLikH0 E Sig δ c k) = _
  rw [supLogLikH0_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]

lemma supLikelihoodH1_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    supLikelihoodH1 E Sig δ c k =
      Real.exp (gaussConst E Sig - (1 / 2) * Tremoved E Sig δ c k) := by
  unfold supLikelihoodH1
  have hmax : ∃ p0 : (β → ℝ) × (Fin (d k) → ℝ),
      ∀ p : (β → ℝ) × (Fin (d k) → ℝ),
        logLikH1 E Sig δ c k p.1 p.2 ≤ logLikH1 E Sig δ c k p0.1 p0.2 := by
    obtain ⟨p0, hp0⟩ := fullObj_attained_Tremoved (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k
    refine ⟨p0, ?_⟩
    intro p
    unfold logLikH1
    have hle := Tremoved_le_fullObj (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k p.1 p.2
    rw [hp0]
    linarith
  rw [sSup_exp_range_eq (fun p : (β → ℝ) × (Fin (d k) → ℝ) =>
    logLikH1 E Sig δ c k p.1 p.2) hmax]
  change Real.exp (supLogLikH1 E Sig δ c k) = _
  rw [supLogLikH1_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]

lemma part3_glrt_log_ratio (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    let Λ : ℝ := supLikelihoodH1 E Sig δ c k / supLikelihoodH0 E Sig δ c k
    2 * Real.log Λ = deltaEStat E Sig δ c k := by
  intro Λ
  have h1 := supLikelihoodH1_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  have h0 := supLikelihoodH0_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  have hpos1 : 0 < supLikelihoodH1 E Sig δ c k := by
    rw [h1]; exact Real.exp_pos _
  have hpos0 : 0 < supLikelihoodH0 E Sig δ c k := by
    rw [h0]; exact Real.exp_pos _
  have hne1 : supLikelihoodH1 E Sig δ c k ≠ 0 := ne_of_gt hpos1
  have hne0 : supLikelihoodH0 E Sig δ c k ≠ 0 := ne_of_gt hpos0
  unfold Λ
  rw [Real.log_div hne1 hne0, h1, h0, Real.log_exp, Real.log_exp]
  have hde := part1_deltaE_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  linarith


lemma matInvSqrt_mul_sig (hSig : ∀ k, (Sig k).PosDef) (k : κ) :
    matInvSqrt (Sig k) * Sig k = matSqrt (Sig k) := by
  have hsqrt := matSqrt_mul_self (Sig k) (hSig k).posSemidef
  calc matInvSqrt (Sig k) * Sig k
      = matInvSqrt (Sig k) * (matSqrt (Sig k) * matSqrt (Sig k)) := by rw [hsqrt]
    _ = (matInvSqrt (Sig k) * matSqrt (Sig k)) * matSqrt (Sig k) := by rw [Matrix.mul_assoc]
    _ = matSqrt (Sig k) := by rw [matInvSqrt_mul_matSqrt (Sig k) (hSig k), Matrix.one_mul]

lemma matSqrt_mul_inv_sig (hSig : ∀ k, (Sig k).PosDef) (k : κ) :
    matSqrt (Sig k) * (Sig k)⁻¹ = matInvSqrt (Sig k) := by
  have hinv := matInvSqrt_mul_self (Sig k) (hSig k)
  calc matSqrt (Sig k) * (Sig k)⁻¹
      = matSqrt (Sig k) * (matInvSqrt (Sig k) * matInvSqrt (Sig k)) := by rw [hinv]
    _ = (matSqrt (Sig k) * matInvSqrt (Sig k)) * matInvSqrt (Sig k) := by rw [Matrix.mul_assoc]
    _ = matInvSqrt (Sig k) := by rw [matSqrt_mul_matInvSqrt (Sig k) (hSig k), Matrix.one_mul]

lemma matSqrt_mulVec_inv_sig (hSig : ∀ k, (Sig k).PosDef) (k : κ) (Δ : Fin (d k) → ℝ) :
    matSqrt (Sig k) *ᵥ ((Sig k)⁻¹ *ᵥ Δ) = matInvSqrt (Sig k) *ᵥ Δ := by
  have hmv := Matrix.mulVec_mulVec Δ (matSqrt (Sig k)) ((Sig k)⁻¹)
  rw [hmv, matSqrt_mul_inv_sig hSig k]

lemma matSqrt_mul_invSig_mul_matSqrt (hSig : ∀ k, (Sig k).PosDef) (k : κ) :
    matSqrt (Sig k) * (Sig k)⁻¹ * matSqrt (Sig k) = 1 := by
  rw [matSqrt_mul_inv_sig hSig k]
  exact matInvSqrt_mul_matSqrt (Sig k) (hSig k)

lemma matInvSqrt_mul_sig_mul_invSqrt (hSig : ∀ k, (Sig k).PosDef) (k : κ) :
    matInvSqrt (Sig k) * Sig k * matInvSqrt (Sig k) = 1 := by
  rw [matInvSqrt_mul_sig hSig k]
  exact matSqrt_mul_matInvSqrt (Sig k) (hSig k)

noncomputable def Hmat (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (k : κ) : Matrix (Fin (d k)) (Fin (d k)) ℝ :=
  matInvSqrt (Sig k) * A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ * matInvSqrt (Sig k)

lemma Hmat_transpose (hSig : ∀ k, (Sig k).PosDef) (hL : (L E Sig δ).PosDef) (k : κ) :
    (Hmat E Sig δ k)ᵀ = Hmat E Sig δ k := by
  unfold Hmat
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, matInvSqrt_transpose,
    inv_transpose_of_posDef_gen hL]
  simp only [Matrix.mul_assoc]

lemma transpose_mul_P_mul_block (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (E k)ᵀ * P E Sig δ * E k = Smat E Sig δ k * (Sig k)⁻¹ := by
  unfold P Smat
  have h1 : (E k)ᵀ * (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * E k =
      A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ * (Sig k)⁻¹ := by
    have hsplit : (E k)ᵀ * (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * E k =
        ((E k)ᵀ * δ) * (L E Sig δ)⁻¹ * (δᵀ * M E Sig * E k) := by
      simp only [Matrix.mul_assoc]
    rw [hsplit]
    rw [delta_transpose_M_mul_block (E := E) (Sig := Sig) (δ := δ) hE k]
    unfold A
    simp only [Matrix.mul_assoc]
  calc (E k)ᵀ * (1 - δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * E k
      = (E k)ᵀ * E k - (E k)ᵀ * (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * E k := by
        simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    _ = 1 - A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ * (Sig k)⁻¹ := by
        rw [hE.self_mul k, h1]
    _ = (Sig k - A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ) * (Sig k)⁻¹ := by
        rw [Matrix.sub_mul]
        have hSigSig : Sig k * (Sig k)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv (Sig k)
            ((Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit)
        rw [hSigSig]

lemma invSqrt_Smat_invSqrt (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    matInvSqrt (Sig k) * Smat E Sig δ k * matInvSqrt (Sig k) =
      1 - Hmat E Sig δ k := by
  unfold Smat Hmat
  have hfirst : matInvSqrt (Sig k) * Sig k * matInvSqrt (Sig k) = 1 :=
    matInvSqrt_mul_sig_mul_invSqrt hSig k
  calc matInvSqrt (Sig k) * (Sig k - A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ) *
        matInvSqrt (Sig k)
      = matInvSqrt (Sig k) * Sig k * matInvSqrt (Sig k) -
          matInvSqrt (Sig k) * A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ *
            matInvSqrt (Sig k) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 - matInvSqrt (Sig k) * A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ *
          matInvSqrt (Sig k) := by rw [hfirst]
    _ = 1 - matInvSqrt (Sig k) * A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ *
          matInvSqrt (Sig k) := rfl

lemma Smat_eq_sqrt_one_minus_H (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    Smat E Sig δ k = matSqrt (Sig k) * (1 - Hmat E Sig δ k) * matSqrt (Sig k) := by
  have hsig : matSqrt (Sig k) * matInvSqrt (Sig k) = 1 :=
    matSqrt_mul_matInvSqrt (Sig k) (hSig k)
  have hsig' : matInvSqrt (Sig k) * matSqrt (Sig k) = 1 :=
    matInvSqrt_mul_matSqrt (Sig k) (hSig k)
  symm
  calc matSqrt (Sig k) * (1 - Hmat E Sig δ k) * matSqrt (Sig k)
      = matSqrt (Sig k) * (matInvSqrt (Sig k) * Smat E Sig δ k * matInvSqrt (Sig k)) *
          matSqrt (Sig k) := by
        rw [invSqrt_Smat_invSqrt (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
    _ = (matSqrt (Sig k) * matInvSqrt (Sig k)) * Smat E Sig δ k *
          (matInvSqrt (Sig k) * matSqrt (Sig k)) := by
        simp only [Matrix.mul_assoc]
    _ = Smat E Sig δ k := by
        rw [hsig, hsig', Matrix.one_mul, Matrix.mul_one]

lemma matInvSqrt_mul_Smat (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    matInvSqrt (Sig k) * Smat E Sig δ k = (1 - Hmat E Sig δ k) * matSqrt (Sig k) := by
  have h := invSqrt_Smat_invSqrt (E := E) (Sig := Sig) (δ := δ) hE hSig hL k
  have hsm : matInvSqrt (Sig k) * matSqrt (Sig k) = 1 :=
    matInvSqrt_mul_matSqrt (Sig k) (hSig k)
  have hstep : (matInvSqrt (Sig k) * Smat E Sig δ k * matInvSqrt (Sig k)) *
      matSqrt (Sig k) = matInvSqrt (Sig k) * Smat E Sig δ k := by
    calc (matInvSqrt (Sig k) * Smat E Sig δ k * matInvSqrt (Sig k)) * matSqrt (Sig k)
        = (matInvSqrt (Sig k) * Smat E Sig δ k) * (matInvSqrt (Sig k) * matSqrt (Sig k)) := by
          simp only [Matrix.mul_assoc]
      _ = matInvSqrt (Sig k) * Smat E Sig δ k := by rw [hsm, Matrix.mul_one]
  rw [← hstep, h]

lemma hBlock_eq_S_mulVec_of_noiseless (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    hBlock E Sig δ c k = Smat E Sig δ k *ᵥ ((Sig k)⁻¹ *ᵥ Δ) := by
  unfold hBlock
  rw [hHat_eq_Pc (E := E) (Sig := Sig) (δ := δ) (c := c) hL]
  have hPδ : P E Sig δ *ᵥ (δ *ᵥ xtrue) = 0 := by
    have hmv := Matrix.mulVec_mulVec xtrue (P E Sig δ) δ
    rw [hmv, P_mul_delta (E := E) (Sig := Sig) (δ := δ) hL, Matrix.zero_mulVec]
  have hP_E : (E k)ᵀ *ᵥ (P E Sig δ *ᵥ (E k *ᵥ Δ)) =
      ((E k)ᵀ * P E Sig δ * E k) *ᵥ Δ := by
    have h1 : (E k)ᵀ *ᵥ (P E Sig δ *ᵥ (E k *ᵥ Δ)) =
        ((E k)ᵀ * P E Sig δ) *ᵥ (E k *ᵥ Δ) :=
      Matrix.mulVec_mulVec (E k *ᵥ Δ) ((E k)ᵀ) (P E Sig δ)
    rw [h1]
    exact Matrix.mulVec_mulVec Δ ((E k)ᵀ * P E Sig δ) (E k)
  rw [hnoise, Matrix.mulVec_add, Matrix.mulVec_add, hPδ, Matrix.mulVec_zero, zero_add]
  rw [hP_E, transpose_mul_P_mul_block (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  exact (Matrix.mulVec_mulVec Δ (Smat E Sig δ k) ((Sig k)⁻¹)).symm


lemma one_minus_H_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (1 - Hmat E Sig δ k)ᵀ = 1 - Hmat E Sig δ k := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Hmat_transpose (E := E) (Sig := Sig) (δ := δ) hSig hL k]

lemma whitened_hBlock_eq_noiseless (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    matInvSqrt (Sig k) *ᵥ hBlock E Sig δ c k =
      (1 - Hmat E Sig δ k) *ᵥ (matInvSqrt (Sig k) *ᵥ Δ) := by
  have hb := hBlock_eq_S_mulVec_of_noiseless (E := E) (Sig := Sig) (δ := δ) (c := c)
    hE hSig hL k xtrue Δ hnoise
  let w : Fin (d k) → ℝ := (Sig k)⁻¹ *ᵥ Δ
  rw [hb]
  change matInvSqrt (Sig k) *ᵥ (Smat E Sig δ k *ᵥ w) = _
  have h1 : matInvSqrt (Sig k) *ᵥ (Smat E Sig δ k *ᵥ w) =
      (matInvSqrt (Sig k) * Smat E Sig δ k) *ᵥ w :=
    Matrix.mulVec_mulVec w (matInvSqrt (Sig k)) (Smat E Sig δ k)
  rw [h1, matInvSqrt_mul_Smat (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  have h2 : ((1 - Hmat E Sig δ k) * matSqrt (Sig k)) *ᵥ w =
      (1 - Hmat E Sig δ k) *ᵥ (matSqrt (Sig k) *ᵥ w) :=
    (Matrix.mulVec_mulVec w (1 - Hmat E Sig δ k) (matSqrt (Sig k))).symm
  rw [h2]
  have h3 : matSqrt (Sig k) *ᵥ w = matInvSqrt (Sig k) *ᵥ Δ := by
    change matSqrt (Sig k) *ᵥ ((Sig k)⁻¹ *ᵥ Δ) = _
    exact matSqrt_mulVec_inv_sig hSig k Δ
  rw [h3]

lemma whitened_norm_noiseless (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    hBlock E Sig δ c k ⬝ᵥ ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) =
      (matInvSqrt (Sig k) *ᵥ Δ) ⬝ᵥ
        ((1 - Hmat E Sig δ k) *ᵥ ((1 - Hmat E Sig δ k) *ᵥ (matInvSqrt (Sig k) *ᵥ Δ))) := by
  let tildeΔ : Fin (d k) → ℝ := matInvSqrt (Sig k) *ᵥ Δ
  let u : Fin (d k) → ℝ := matInvSqrt (Sig k) *ᵥ hBlock E Sig δ c k
  have hu : u = (1 - Hmat E Sig δ k) *ᵥ tildeΔ :=
    whitened_hBlock_eq_noiseless (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k xtrue Δ hnoise
  have hsqrt_u : matSqrt (Sig k) *ᵥ u = hBlock E Sig δ c k := by
    change matSqrt (Sig k) *ᵥ (matInvSqrt (Sig k) *ᵥ hBlock E Sig δ c k) = hBlock E Sig δ c k
    have hmv := Matrix.mulVec_mulVec (hBlock E Sig δ c k) (matSqrt (Sig k))
      (matInvSqrt (Sig k))
    rw [hmv, matSqrt_mul_matInvSqrt (Sig k) (hSig k), Matrix.one_mulVec]
  have hnorm : hBlock E Sig δ c k ⬝ᵥ ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) = u ⬝ᵥ u := by
    rw [← hsqrt_u]
    have h1 : matSqrt (Sig k) *ᵥ u ⬝ᵥ ((Sig k)⁻¹ *ᵥ (matSqrt (Sig k) *ᵥ u)) =
        u ⬝ᵥ ((matSqrt (Sig k))ᵀ *ᵥ ((Sig k)⁻¹ *ᵥ (matSqrt (Sig k) *ᵥ u))) :=
      dot_mulVec_transpose (matSqrt (Sig k)) u ((Sig k)⁻¹ *ᵥ (matSqrt (Sig k) *ᵥ u))
    rw [h1]
    simp only [matSqrt_transpose]
    have h2 : matSqrt (Sig k) *ᵥ ((Sig k)⁻¹ *ᵥ (matSqrt (Sig k) *ᵥ u)) =
        (matSqrt (Sig k) * (Sig k)⁻¹ * matSqrt (Sig k)) *ᵥ u := by
      have hmv1 := Matrix.mulVec_mulVec (matSqrt (Sig k) *ᵥ u) (matSqrt (Sig k))
        ((Sig k)⁻¹)
      rw [hmv1]
      have hmv2 := Matrix.mulVec_mulVec u (matSqrt (Sig k) * (Sig k)⁻¹)
        (matSqrt (Sig k))
      exact hmv2
    rw [h2, matSqrt_mul_invSig_mul_matSqrt hSig k, Matrix.one_mulVec]
  rw [hnorm, hu]
  have hA : (1 - Hmat E Sig δ k) *ᵥ tildeΔ ⬝ᵥ ((1 - Hmat E Sig δ k) *ᵥ tildeΔ) =
      tildeΔ ⬝ᵥ ((1 - Hmat E Sig δ k)ᵀ *ᵥ ((1 - Hmat E Sig δ k) *ᵥ tildeΔ)) :=
    dot_mulVec_transpose (1 - Hmat E Sig δ k) tildeΔ ((1 - Hmat E Sig δ k) *ᵥ tildeΔ)
  rw [hA, one_minus_H_transpose (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]

lemma psInv_dot_self_sq {γ : Type*} [Fintype γ] [DecidableEq γ]
    {S : Matrix γ γ ℝ} (hS : S.PosSemidef) (w : γ → ℝ) :
    (S *ᵥ w) ⬝ᵥ (psInv S *ᵥ (S *ᵥ w)) = w ⬝ᵥ (S *ᵥ w) := by
  have hSsym : Sᵀ = S := by
    have hh := hS.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have h1 : (S *ᵥ w) ⬝ᵥ (psInv S *ᵥ (S *ᵥ w)) =
      w ⬝ᵥ (Sᵀ *ᵥ (psInv S *ᵥ (S *ᵥ w))) :=
    dot_mulVec_transpose S w (psInv S *ᵥ (S *ᵥ w))
  rw [h1, hSsym]
  congr 1
  have hmv1 := Matrix.mulVec_mulVec w (psInv S) S
  have hmv2 := Matrix.mulVec_mulVec w S (psInv S * S)
  rw [hmv1, hmv2]
  have hmp : S * (psInv S * S) = S := by
    rw [← Matrix.mul_assoc]
    exact psInv_mul_self_mul S hS
  rw [hmp]

lemma deltaE_noiseless_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    deltaEStat E Sig δ c k =
      (matInvSqrt (Sig k) *ᵥ Δ) ⬝ᵥ ((1 - Hmat E Sig δ k) *ᵥ (matInvSqrt (Sig k) *ᵥ Δ)) := by
  let w : Fin (d k) → ℝ := (Sig k)⁻¹ *ᵥ Δ
  let tildeΔ : Fin (d k) → ℝ := matInvSqrt (Sig k) *ᵥ Δ
  have hb := hBlock_eq_S_mulVec_of_noiseless (E := E) (Sig := Sig) (δ := δ) (c := c)
    hE hSig hL k xtrue Δ hnoise
  have hq : (Smat E Sig δ k *ᵥ w) ⬝ᵥ (psInv (Smat E Sig δ k) *ᵥ (Smat E Sig δ k *ᵥ w)) =
      w ⬝ᵥ (Smat E Sig δ k *ᵥ w) :=
    psInv_dot_self_sq (Smat_posSemidef (E := E) (Sig := Sig) (δ := δ) hE hSig hL k) w
  unfold deltaEStat
  rw [hb, hq]
  have hS := Smat_eq_sqrt_one_minus_H (E := E) (Sig := Sig) (δ := δ) hE hSig hL k
  rw [hS]
  have hstep : w ⬝ᵥ ((matSqrt (Sig k) * (1 - Hmat E Sig δ k) * matSqrt (Sig k)) *ᵥ w) =
      (matSqrt (Sig k) *ᵥ w) ⬝ᵥ ((1 - Hmat E Sig δ k) *ᵥ (matSqrt (Sig k) *ᵥ w)) := by
    have hmv1 : ((matSqrt (Sig k) * (1 - Hmat E Sig δ k) * matSqrt (Sig k)) *ᵥ w) =
        matSqrt (Sig k) *ᵥ ((1 - Hmat E Sig δ k) *ᵥ (matSqrt (Sig k) *ᵥ w)) := by
      have hA : ((matSqrt (Sig k) * (1 - Hmat E Sig δ k) * matSqrt (Sig k)) *ᵥ w) =
          (matSqrt (Sig k) * (1 - Hmat E Sig δ k)) *ᵥ (matSqrt (Sig k) *ᵥ w) :=
        (Matrix.mulVec_mulVec w (matSqrt (Sig k) * (1 - Hmat E Sig δ k)) (matSqrt (Sig k))).symm
      rw [hA]
      have hB : (matSqrt (Sig k) * (1 - Hmat E Sig δ k)) *ᵥ (matSqrt (Sig k) *ᵥ w) =
          matSqrt (Sig k) *ᵥ ((1 - Hmat E Sig δ k) *ᵥ (matSqrt (Sig k) *ᵥ w)) :=
        (Matrix.mulVec_mulVec (matSqrt (Sig k) *ᵥ w) (matSqrt (Sig k)) (1 - Hmat E Sig δ k)).symm
      exact hB
    rw [hmv1]
    have hadj := dot_mulVec_left (matSqrt (Sig k)) w
      ((1 - Hmat E Sig δ k) *ᵥ (matSqrt (Sig k) *ᵥ w))
    rw [hadj]
    simp only [matSqrt_transpose]
  rw [hstep]
  have htilde : matSqrt (Sig k) *ᵥ w = tildeΔ := by
    change matSqrt (Sig k) *ᵥ ((Sig k)⁻¹ *ᵥ Δ) = _
    exact matSqrt_mulVec_inv_sig hSig k Δ
  rw [htilde]

lemma looObj_nonneg (hSig : ∀ k, (Sig k).PosDef) (k : κ) (x : β → ℝ) :
    0 ≤ looObj E Sig δ c k x := by
  unfold looObj
  apply Finset.sum_nonneg
  intro l hl
  have h := (hSig l).inv.posSemidef.dotProduct_mulVec_nonneg
    (A E δ l *ᵥ x - (E l)ᵀ *ᵥ c)
  change 0 ≤ _ at h
  exact h

lemma looObj_eq_zero_of_noiseless (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    looObj E Sig δ c k xtrue = 0 := by
  unfold looObj
  apply Finset.sum_eq_zero
  intro l hl
  have hlk : l ≠ k := by simpa using (Finset.mem_erase.mp hl).1
  have hcl : (E l)ᵀ *ᵥ c = A E δ l *ᵥ xtrue := by
    rw [hnoise]
    rw [Matrix.mulVec_add]
    have h1 : (E l)ᵀ *ᵥ (δ *ᵥ xtrue) = A E δ l *ᵥ xtrue := by
      unfold A; exact Matrix.mulVec_mulVec xtrue ((E l)ᵀ) δ
    have h2 : (E l)ᵀ *ᵥ (E k *ᵥ Δ) = 0 := block_orth_apply hE l k hlk Δ
    rw [h1, h2, add_zero]
  have hzero : A E δ l *ᵥ xtrue - (E l)ᵀ *ᵥ c = 0 := by
    rw [hcl, sub_self]
  rw [hzero]
  simp

lemma Tremoved_eq_zero_of_noiseless (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    Tremoved E Sig δ c k = 0 := by
  have hnonneg : ∀ x : β → ℝ, 0 ≤ looObj E Sig δ c k x := looObj_nonneg (E := E) (Sig := Sig)
    (δ := δ) (c := c) hSig k
  have hbound : BddBelow (Set.range (looObj E Sig δ c k)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hnonneg x
  have hz := looObj_eq_zero_of_noiseless (E := E) (Sig := Sig) (δ := δ) (c := c)
    hE hSig k xtrue Δ hnoise
  have h1 : Tremoved E Sig δ c k ≤ 0 := by
    unfold Tremoved
    have hmem : looObj E Sig δ c k xtrue ∈ Set.range (looObj E Sig δ c k) := ⟨xtrue, rfl⟩
    have hle := csInf_le hbound hmem
    rwa [hz] at hle
  have h2 : 0 ≤ Tremoved E Sig δ c k := by
    unfold Tremoved
    exact le_csInf (s := Set.range (looObj E Sig δ c k))
      ⟨looObj E Sig δ c k xtrue, ⟨xtrue, rfl⟩⟩
      (by rintro _ ⟨x, rfl⟩; exact hnonneg x)
  exact le_antisymm h1 h2

lemma Tstat_noiseless_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    Tstat E Sig δ c =
      (matInvSqrt (Sig k) *ᵥ Δ) ⬝ᵥ ((1 - Hmat E Sig δ k) *ᵥ (matInvSqrt (Sig k) *ᵥ Δ)) := by
  have hde := deltaE_noiseless_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k xtrue Δ hnoise
  have htr := Tremoved_eq_zero_of_noiseless (E := E) (Sig := Sig) (δ := δ) (c := c)
    hE hSig k xtrue Δ hnoise
  have hpart := part1_deltaE_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  rw [htr, sub_zero] at hpart
  rw [hpart, hde]


lemma P_transpose_eq (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    (P E Sig δ)ᵀ = 1 - M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ := by
  unfold P
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, M_transpose (E := E) (Sig := Sig) hE hSig,
    inv_transpose_of_posDef_gen hL]
  simp only [Matrix.mul_assoc]

lemma P_mul_SigBar (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    P E Sig δ * SigBar E Sig = SigBar E Sig - δ * (L E Sig δ)⁻¹ * δᵀ := by
  unfold P
  rw [Matrix.sub_mul, Matrix.one_mul]
  have hMS : M E Sig * SigBar E Sig = 1 :=
    SigBarInv_mul_SigBar (E := E) (Sig := Sig) hE hSig
  have hterm : (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * SigBar E Sig =
      δ * (L E Sig δ)⁻¹ * δᵀ := by
    calc (δ * (L E Sig δ)⁻¹ * δᵀ * M E Sig) * SigBar E Sig
        = δ * (L E Sig δ)⁻¹ * δᵀ * (M E Sig * SigBar E Sig) := by
          simp only [Matrix.mul_assoc]
      _ = δ * (L E Sig δ)⁻¹ * δᵀ * 1 := by rw [hMS]
      _ = δ * (L E Sig δ)⁻¹ * δᵀ := by rw [Matrix.mul_one]
  rw [hterm]

lemma delta_transpose_mul_P_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    δᵀ * (P E Sig δ)ᵀ = 0 := by
  rw [P_transpose_eq (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
  rw [Matrix.mul_sub, Matrix.mul_one]
  have hterm : δᵀ * (M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ) = δᵀ := by
    have hassoc : δᵀ * (M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ) =
        (δᵀ * M E Sig * δ) * (L E Sig δ)⁻¹ * δᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    have hLdef : δᵀ * M E Sig * δ = L E Sig δ := rfl
    rw [hLdef]
    have hLinv := L_mul_inv (E := E) (Sig := Sig) (δ := δ) hL
    rw [hLinv, Matrix.one_mul]
  rw [hterm, sub_self]

lemma SigBar_mul_P_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    SigBar E Sig * (P E Sig δ)ᵀ = SigBar E Sig - δ * (L E Sig δ)⁻¹ * δᵀ := by
  rw [P_transpose_eq (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
  rw [Matrix.mul_sub, Matrix.mul_one]
  have hSM : SigBar E Sig * M E Sig = 1 :=
    SigBar_mul_SigBarInv (E := E) (Sig := Sig) hE hSig
  have hterm : SigBar E Sig * (M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ) =
      δ * (L E Sig δ)⁻¹ * δᵀ := by
    calc SigBar E Sig * (M E Sig * δ * (L E Sig δ)⁻¹ * δᵀ)
        = (SigBar E Sig * M E Sig) * (δ * (L E Sig δ)⁻¹ * δᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix α α ℝ) * (δ * (L E Sig δ)⁻¹ * δᵀ) := by rw [hSM]
      _ = δ * (L E Sig δ)⁻¹ * δᵀ := by
          simpa using (Matrix.one_mul (δ * (L E Sig δ)⁻¹ * δᵀ))
  rw [hterm]

lemma P_mul_SigBar_mul_P_transpose (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) :
    P E Sig δ * SigBar E Sig * (P E Sig δ)ᵀ = SigBar E Sig - δ * (L E Sig δ)⁻¹ * δᵀ := by
  calc P E Sig δ * SigBar E Sig * (P E Sig δ)ᵀ
      = (P E Sig δ * SigBar E Sig) * (P E Sig δ)ᵀ := by rw [Matrix.mul_assoc]
    _ = (SigBar E Sig - δ * (L E Sig δ)⁻¹ * δᵀ) * (P E Sig δ)ᵀ := by
        rw [P_mul_SigBar (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
    _ = SigBar E Sig * (P E Sig δ)ᵀ - (δ * (L E Sig δ)⁻¹ * δᵀ) * (P E Sig δ)ᵀ := by
        rw [Matrix.sub_mul]
    _ = SigBar E Sig * (P E Sig δ)ᵀ - δ * (L E Sig δ)⁻¹ * (δᵀ * (P E Sig δ)ᵀ) := by
        rw [Matrix.mul_assoc]
    _ = SigBar E Sig * (P E Sig δ)ᵀ - 0 := by
        rw [delta_transpose_mul_P_transpose (E := E) (Sig := Sig) (δ := δ) hE hSig hL]
        simp
    _ = SigBar E Sig * (P E Sig δ)ᵀ := by rw [sub_zero]
    _ = SigBar E Sig - δ * (L E Sig δ)⁻¹ * δᵀ := by
        rw [SigBar_mul_P_transpose (E := E) (Sig := Sig) (δ := δ) hE hSig hL]

lemma covariance_block_eq_Smat (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (E k)ᵀ * P E Sig δ * SigBar E Sig * (P E Sig δ)ᵀ * E k = Smat E Sig δ k := by
  have hPSP := P_mul_SigBar_mul_P_transpose (E := E) (Sig := Sig) (δ := δ) hE hSig hL
  calc (E k)ᵀ * P E Sig δ * SigBar E Sig * (P E Sig δ)ᵀ * E k
      = (E k)ᵀ * (P E Sig δ * SigBar E Sig * (P E Sig δ)ᵀ) * E k := by
        simp only [Matrix.mul_assoc]
    _ = (E k)ᵀ * (SigBar E Sig - δ * (L E Sig δ)⁻¹ * δᵀ) * E k := by rw [hPSP]
    _ = (E k)ᵀ * SigBar E Sig * E k -
          ((E k)ᵀ * δ) * (L E Sig δ)⁻¹ * (δᵀ * E k) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (E k)ᵀ * SigBar E Sig * E k -
          A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ := by
        unfold A
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Sig k - A E δ k * (L E Sig δ)⁻¹ * (A E δ k)ᵀ := by
        rw [block_transpose_mul_SigBar_mul_block_self hE k]
    _ = Smat E Sig δ k := by rfl

lemma rank_Smat_eq_rank_Qblock (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (Smat E Sig δ k).rank = (Qblock E Sig δ k).rank := by
  rw [Smat_eq_Sig_mul_Qblock_mul_Sig (E := E) (Sig := Sig) (δ := δ) hE hSig hL k]
  have hdet : IsUnit (Sig k).det :=
    (Matrix.isUnit_iff_isUnit_det (Sig k)).mp (hSig k).isUnit
  calc (Sig k * Qblock E Sig δ k * Sig k).rank
      = (Sig k * Qblock E Sig δ k).rank :=
        Matrix.rank_mul_eq_left_of_isUnit_det (Sig k) (Sig k * Qblock E Sig δ k) hdet
    _ = (Qblock E Sig δ k).rank :=
        Matrix.rank_mul_eq_right_of_isUnit_det (Sig k) (Qblock E Sig δ k) hdet


lemma L_posDef_of_injective (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hδinj : Function.Injective (Matrix.mulVec δ)) :
    (L E Sig δ).PosDef := by
  have hM := M_posDef (E := E) (Sig := Sig) hE hSig
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact L_transpose (E := E) (Sig := Sig) (δ := δ) hE hSig
  · intro x hx
    have hδx : δ *ᵥ x ≠ 0 := by
      intro h
      apply hx
      have hzero : δ *ᵥ x = δ *ᵥ 0 := by simpa using h
      exact hδinj hzero
    have hquad : star x ⬝ᵥ (L E Sig δ *ᵥ x) =
        (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x)) := by
      change x ⬝ᵥ (L E Sig δ *ᵥ x) =
        (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x))
      exact (quad_pullback_gen δ (M E Sig) x).symm
    rw [hquad]
    have hpos := hM.dotProduct_mulVec_pos hδx
    change 0 < (δ *ᵥ x) ⬝ᵥ (M E Sig *ᵥ (δ *ᵥ x)) at hpos
    exact hpos

end Core

end LeanProofs.Theorem1
