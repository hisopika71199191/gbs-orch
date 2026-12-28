import Mathlib
import LeanProofs.Theorem1.Basic

/-! # Proposition 1, structural projector algebra

Finite-dimensional linear algebra for the augmented grounded sheaf setup of
Proposition 1 (`prop:detection`).  We work on row index type `Fin (m + n)`, where
`m` is the obstruction dimension (`m_E`) and `n` is the number of internal agents
(`n_I`), so the projector has trace `m`.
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
open scoped Matrix Matrix.Norms.L2Operator
open LeanProofs.Theorem1

namespace LeanProofs.Prop1

noncomputable section

variable {m n : ℕ}

/-- Full column rank of a rectangular real matrix, stated as injectivity on vectors. -/
def FullColumnRank (δ : Matrix (Fin (m + n)) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, δ *ᵥ v = 0 → v = 0

/-- The standardized design matrix `W = Σ^{-1/2} δ_I`. -/
def W (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) : Matrix (Fin (m + n)) (Fin n) ℝ :=
  matInvSqrt Sig * δ

/-- The information matrix `L_II = δ_Iᵀ Σ^{-1} δ_I`. -/
def LII (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  δᵀ * Sig⁻¹ * δ

/-- The oblique projector `P_⊥ = I - δ_I L_II^{-1} δ_Iᵀ Σ^{-1}`. -/
def Pperp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  1 - δ * (LII Sig δ)⁻¹ * δᵀ * Sig⁻¹

/-- The Euclidean orthogonal projector `Π_⊥ = Σ^{-1/2} P_⊥ Σ^{1/2}`. -/
def PiPerp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  matInvSqrt Sig * Pperp Sig δ * matSqrt Sig

/-- The transformed signal vector `z^{true} = Σ^{-1/2} c^{true}`. -/
def ztrue (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (ctrue : Fin (m + n) → ℝ) : Fin (m + n) → ℝ :=
  matInvSqrt Sig *ᵥ ctrue

/-- The observation map `h^{true} = P_⊥ c^{true}`. -/
def htrue (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ)
    (ctrue : Fin (m + n) → ℝ) : Fin (m + n) → ℝ :=
  Pperp Sig δ *ᵥ ctrue

/-- The transformed mean `μ_⊥ = Σ^{-1/2} h^{true}`. -/
def muPerp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ)
    (ctrue : Fin (m + n) → ℝ) : Fin (m + n) → ℝ :=
  matInvSqrt Sig *ᵥ htrue Sig δ ctrue

/-- The Euclidean squared norm `‖v‖₂² = ∑ i, v_i²` as a dot product. -/
def normSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ v

/-- The test statistic `T_{H^1} = ĥᵀ Σ^{-1} ĥ`. -/
def TH1 (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ)
    (c : Fin (m + n) → ℝ) : ℝ :=
  (htrue Sig δ c) ⬝ᵥ (Sig⁻¹ *ᵥ (htrue Sig δ c))

/-! ### Dot-product and inverse-transpose helpers -/

lemma dotProduct_mulVec_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  calc
    (A *ᵥ v) ⬝ᵥ w = w ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _
    _ = (w ᵥ* A) ⬝ᵥ v := by rw [dotProduct_mulVec]
    _ = (Aᵀ *ᵥ w) ⬝ᵥ v := by
      have h := vecMul_transpose Aᵀ w
      simp only [transpose_transpose] at h
      rw [h]
    _ = v ⬝ᵥ (Aᵀ *ᵥ w) := dotProduct_comm _ _

lemma matInvSqrt_sq (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (hSig : Sig.PosDef) :
    matInvSqrt Sig * matInvSqrt Sig = Sig⁻¹ :=
  matInvSqrt_mul_self Sig hSig

lemma inv_mul_matSqrt (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (hSig : Sig.PosDef) :
    Sig⁻¹ * matSqrt Sig = matInvSqrt Sig := by
  calc
    Sig⁻¹ * matSqrt Sig
        = (matInvSqrt Sig * matInvSqrt Sig) * matSqrt Sig := by
          rw [matInvSqrt_mul_self Sig hSig]
    _ = matInvSqrt Sig * (matInvSqrt Sig * matSqrt Sig) := by rw [Matrix.mul_assoc]
    _ = matInvSqrt Sig * 1 := by rw [matInvSqrt_mul_matSqrt Sig hSig]
    _ = matInvSqrt Sig := by rw [Matrix.mul_one]

lemma matSqrt_inv_matSqrt (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) (hSig : Sig.PosDef) :
    matSqrt Sig * Sig⁻¹ * matSqrt Sig = 1 := by
  calc
    matSqrt Sig * Sig⁻¹ * matSqrt Sig
        = matSqrt Sig * (matInvSqrt Sig * matInvSqrt Sig) * matSqrt Sig := by
          rw [matInvSqrt_mul_self Sig hSig]
    _ = (matSqrt Sig * matInvSqrt Sig) * (matInvSqrt Sig * matSqrt Sig) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [matSqrt_mul_matInvSqrt Sig hSig, matInvSqrt_mul_matSqrt Sig hSig]
    _ = 1 := by rw [Matrix.one_mul]

/-! ### Claim 1: `L_II = Wᵀ W` and positive definiteness -/

lemma W_transpose (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) :
    (W Sig δ)ᵀ = δᵀ * matInvSqrt Sig := by
  unfold W
  rw [Matrix.transpose_mul, matInvSqrt_transpose]

lemma WtW_eq_LII (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef) :
    (W Sig δ)ᵀ * W Sig δ = LII Sig δ := by
  rw [W_transpose]
  unfold W LII
  calc
    δᵀ * matInvSqrt Sig * (matInvSqrt Sig * δ)
        = δᵀ * (matInvSqrt Sig * matInvSqrt Sig) * δ := by
          simp only [Matrix.mul_assoc]
    _ = δᵀ * Sig⁻¹ * δ := by rw [matInvSqrt_mul_self Sig hSig]

lemma W_mulVec_injective (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    Function.Injective (W Sig δ).mulVec := by
  intro v w hvw
  have hz : W Sig δ *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have hz' : matInvSqrt Sig *ᵥ (δ *ᵥ (v - w)) = 0 := by
    have h := hz
    rw [W] at h
    rw [← Matrix.mulVec_mulVec] at h
    exact h
  have hδz : δ *ᵥ (v - w) = 0 := by
    have hmul := congrArg (fun u => matSqrt Sig *ᵥ u) hz'
    have hmul' : (matSqrt Sig * matInvSqrt Sig) *ᵥ (δ *ᵥ (v - w)) = 0 := by
      have h := congrArg (fun u => matSqrt Sig *ᵥ u) hz'
      rw [Matrix.mulVec_mulVec] at h
      simpa using h
    simpa [matSqrt_mul_matInvSqrt Sig hSig] using hmul'
  have hsub : v - w = 0 := hδ (v - w) hδz
  exact sub_eq_zero.mp hsub

lemma LII_posDef (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) : (LII Sig δ).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self (W Sig δ)
    (W_mulVec_injective Sig δ hSig hδ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, WtW_eq_LII Sig δ hSig] using h

lemma LII_transpose (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef) :
    (LII Sig δ)ᵀ = LII Sig δ := by
  unfold LII
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSigT : Sig⁻¹ᵀ = Sig⁻¹ := by
    have h := hSig.isHermitian.inv
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hSigT]
  simp only [Matrix.mul_assoc]

lemma LII_inv_transpose (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    ((LII Sig δ)⁻¹)ᵀ = (LII Sig δ)⁻¹ := by
  have h := (LII_posDef Sig δ hSig hδ).isHermitian.inv
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-! ### Claim 2: symmetry and idempotence of `Π_⊥` -/

lemma PiPerp_eq_I_sub (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef) :
    PiPerp Sig δ = 1 - W Sig δ * (LII Sig δ)⁻¹ * (W Sig δ)ᵀ := by
  unfold PiPerp Pperp W
  set A := matInvSqrt Sig
  set B := matSqrt Sig
  set L := LII Sig δ
  have h1 : A * 1 * B = 1 := by
    rw [Matrix.mul_one, matInvSqrt_mul_matSqrt Sig hSig]
  have h2 : A * (δ * L⁻¹ * δᵀ * Sig⁻¹) * B = A * δ * L⁻¹ * (δᵀ * A) := by
    simp only [Matrix.mul_assoc]
    rw [inv_mul_matSqrt Sig hSig]
  calc
    A * (1 - δ * L⁻¹ * δᵀ * Sig⁻¹) * B
        = A * 1 * B - A * (δ * L⁻¹ * δᵀ * Sig⁻¹) * B := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = 1 - A * δ * L⁻¹ * (δᵀ * A) := by rw [h1, h2]
    _ = 1 - (A * δ) * L⁻¹ * (A * δ)ᵀ := by
          have hWA : (A * δ)ᵀ = δᵀ * A := by
            rw [Matrix.transpose_mul]
            change δᵀ * (matInvSqrt Sig)ᵀ = δᵀ * A
            rw [matInvSqrt_transpose]
          rw [hWA]

lemma H_mul_self (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    let H := W Sig δ * (LII Sig δ)⁻¹ * (W Sig δ)ᵀ
    H * H = H := by
  intro H
  set Wm := W Sig δ
  set L := LII Sig δ
  set Wt := (W Sig δ)ᵀ
  have hWtW : Wt * Wm = L := WtW_eq_LII Sig δ hSig
  have hL : L * L⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L
      ((Matrix.isUnit_iff_isUnit_det L).mp (LII_posDef Sig δ hSig hδ).isUnit)
  have hLinv : L⁻¹ * L = 1 :=
    Matrix.nonsing_inv_mul L
      ((Matrix.isUnit_iff_isUnit_det L).mp (LII_posDef Sig δ hSig hδ).isUnit)
  change (Wm * L⁻¹ * Wt) * (Wm * L⁻¹ * Wt) = Wm * L⁻¹ * Wt
  calc
    (Wm * L⁻¹ * Wt) * (Wm * L⁻¹ * Wt)
        = Wm * L⁻¹ * (Wt * Wm) * L⁻¹ * Wt := by
          simp only [Matrix.mul_assoc]
    _ = Wm * L⁻¹ * L * L⁻¹ * Wt := by rw [hWtW]
    _ = Wm * (L⁻¹ * L) * L⁻¹ * Wt := by
          simp only [Matrix.mul_assoc]
    _ = Wm * (1 : Matrix (Fin n) (Fin n) ℝ) * L⁻¹ * Wt := by rw [hLinv]
    _ = Wm * L⁻¹ * Wt := by rw [Matrix.mul_one]

lemma PiPerp_transpose (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    (PiPerp Sig δ)ᵀ = PiPerp Sig δ := by
  rw [PiPerp_eq_I_sub Sig δ hSig]
  rw [Matrix.transpose_sub, Matrix.transpose_one]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [LII_inv_transpose Sig δ hSig hδ]
  simp only [Matrix.mul_assoc]

lemma PiPerp_mul_self (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    PiPerp Sig δ * PiPerp Sig δ = PiPerp Sig δ := by
  rw [PiPerp_eq_I_sub Sig δ hSig]
  set H := W Sig δ * (LII Sig δ)⁻¹ * (W Sig δ)ᵀ
  have hHsq : H * H = H := H_mul_self Sig δ hSig hδ
  calc
    (1 - H) * (1 - H) = 1 - H - H + H * H := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    _ = 1 - H := by rw [hHsq]; abel

lemma PiPerp_idempotent (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    IsIdempotentElem (PiPerp Sig δ) :=
  PiPerp_mul_self Sig δ hSig hδ

/-! ### Claim 3: trace, rank, operator norm -/

lemma trace_H (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    Matrix.trace (W Sig δ * (LII Sig δ)⁻¹ * (W Sig δ)ᵀ) = n := by
  have hL : (LII Sig δ) * (LII Sig δ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (LII Sig δ)
      ((Matrix.isUnit_iff_isUnit_det (LII Sig δ)).mp (LII_posDef Sig δ hSig hδ).isUnit)
  have htr : Matrix.trace (W Sig δ * (LII Sig δ)⁻¹ * (W Sig δ)ᵀ)
      = Matrix.trace ((LII Sig δ) * (LII Sig δ)⁻¹) := by
    calc
      Matrix.trace (W Sig δ * (LII Sig δ)⁻¹ * (W Sig δ)ᵀ)
          = Matrix.trace ((W Sig δ * (LII Sig δ)⁻¹) * (W Sig δ)ᵀ) := rfl
      _ = Matrix.trace ((W Sig δ)ᵀ * (W Sig δ * (LII Sig δ)⁻¹)) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((W Sig δ)ᵀ * W Sig δ * (LII Sig δ)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((LII Sig δ) * (LII Sig δ)⁻¹) := by
            rw [WtW_eq_LII Sig δ hSig]
  rw [htr, hL, Matrix.trace_one, Fintype.card_fin]

lemma trace_PiPerp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    Matrix.trace (PiPerp Sig δ) = m := by
  rw [PiPerp_eq_I_sub Sig δ hSig]
  rw [Matrix.trace_sub]
  rw [Matrix.trace_one, Fintype.card_fin, trace_H Sig δ hSig hδ]
  push_cast
  ring

lemma PiPerp_isStarProjection (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    IsStarProjection (PiPerp Sig δ) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · exact PiPerp_mul_self Sig δ hSig hδ
  · have h := PiPerp_transpose Sig δ hSig hδ
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma PiPerp_ne_zero (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (hm : 1 ≤ m) :
    PiPerp Sig δ ≠ 0 := by
  intro h0
  have htr := trace_PiPerp Sig δ hSig hδ
  rw [h0, Matrix.trace_zero] at htr
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith

lemma PiPerp_opNorm_eq_one (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (hm : 1 ≤ m) :
    ‖PiPerp Sig δ‖ = 1 := by
  have hproj := PiPerp_isStarProjection Sig δ hSig hδ
  have hne := PiPerp_ne_zero Sig δ hSig hδ hm
  exact (IsStarProjection.norm_eq_one_iff hproj).mpr hne

/-! ### Claims 4-7: statistic representation, mean, cross term -/

lemma PiPerp_mulVec_ztrue (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (ctrue : Fin (m + n) → ℝ) :
    PiPerp Sig δ *ᵥ ztrue Sig ctrue = muPerp Sig δ ctrue := by
  unfold PiPerp ztrue muPerp htrue
  set A := matInvSqrt Sig
  set B := matSqrt Sig
  set P := Pperp Sig δ
  calc
    (A * P * B) *ᵥ (A *ᵥ ctrue)
        = ((A * P * B) * A) *ᵥ ctrue :=
          Matrix.mulVec_mulVec (M := A * P * B) (N := A) (v := ctrue)
    _ = ((A * P) * (B * A)) *ᵥ ctrue := by
          rw [Matrix.mul_assoc (A * P) B A]
    _ = ((A * P) * 1) *ᵥ ctrue := by
          rw [matSqrt_mul_matInvSqrt Sig hSig]
    _ = (A * P) *ᵥ ctrue := by rw [Matrix.mul_one]
    _ = A *ᵥ (P *ᵥ ctrue) :=
          (Matrix.mulVec_mulVec (M := A) (N := P) (v := ctrue)).symm

lemma PiPerp_mulVec_muPerp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (ctrue : Fin (m + n) → ℝ) :
    PiPerp Sig δ *ᵥ muPerp Sig δ ctrue = muPerp Sig δ ctrue := by
  have hz := PiPerp_mulVec_ztrue Sig δ hSig ctrue
  calc
    PiPerp Sig δ *ᵥ muPerp Sig δ ctrue
        = PiPerp Sig δ *ᵥ (PiPerp Sig δ *ᵥ ztrue Sig ctrue) := by rw [hz]
    _ = (PiPerp Sig δ * PiPerp Sig δ) *ᵥ ztrue Sig ctrue :=
          Matrix.mulVec_mulVec (M := PiPerp Sig δ) (N := PiPerp Sig δ) (v := ztrue Sig ctrue)
    _ = PiPerp Sig δ *ᵥ ztrue Sig ctrue := by rw [PiPerp_mul_self Sig δ hSig hδ]
    _ = muPerp Sig δ ctrue := hz

lemma normSq_matInvSqrt_mulVec (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (hSig : Sig.PosDef) (h : Fin (m + n) → ℝ) :
    normSq (matInvSqrt Sig *ᵥ h) = h ⬝ᵥ (Sig⁻¹ *ᵥ h) := by
  unfold normSq
  calc
    (matInvSqrt Sig *ᵥ h) ⬝ᵥ (matInvSqrt Sig *ᵥ h)
        = h ⬝ᵥ ((matInvSqrt Sig)ᵀ *ᵥ (matInvSqrt Sig *ᵥ h)) :=
          dotProduct_mulVec_transpose (matInvSqrt Sig) h (matInvSqrt Sig *ᵥ h)
    _ = h ⬝ᵥ (((matInvSqrt Sig)ᵀ * matInvSqrt Sig) *ᵥ h) := by
          rw [Matrix.mulVec_mulVec]
    _ = h ⬝ᵥ (Sig⁻¹ *ᵥ h) := by
          rw [matInvSqrt_transpose, matInvSqrt_mul_self Sig hSig]

lemma normSq_muPerp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (ctrue : Fin (m + n) → ℝ) :
    normSq (muPerp Sig δ ctrue) = (htrue Sig δ ctrue) ⬝ᵥ (Sig⁻¹ *ᵥ htrue Sig δ ctrue) := by
  unfold muPerp
  exact normSq_matInvSqrt_mulVec Sig hSig (htrue Sig δ ctrue)

lemma normSq_eq_matSqrt (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (hSig : Sig.PosDef) (y : Fin (m + n) → ℝ) :
    (matSqrt Sig *ᵥ y) ⬝ᵥ (Sig⁻¹ *ᵥ (matSqrt Sig *ᵥ y)) = normSq y := by
  unfold normSq
  calc
    (matSqrt Sig *ᵥ y) ⬝ᵥ (Sig⁻¹ *ᵥ (matSqrt Sig *ᵥ y))
        = y ⬝ᵥ ((matSqrt Sig)ᵀ *ᵥ (Sig⁻¹ *ᵥ (matSqrt Sig *ᵥ y))) :=
          dotProduct_mulVec_transpose (matSqrt Sig) y (Sig⁻¹ *ᵥ (matSqrt Sig *ᵥ y))
    _ = y ⬝ᵥ ((matSqrt Sig * Sig⁻¹ * matSqrt Sig) *ᵥ y) := by
          rw [matSqrt_transpose]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ (1 *ᵥ y) := by rw [matSqrt_inv_matSqrt Sig hSig]
    _ = y ⬝ᵥ y := by rw [Matrix.one_mulVec]

lemma TH1_eq_normSq (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (c : Fin (m + n) → ℝ) :
    TH1 Sig δ c = normSq (PiPerp Sig δ *ᵥ (matInvSqrt Sig *ᵥ c)) := by
  unfold TH1
  set z := matInvSqrt Sig *ᵥ c
  have hz : PiPerp Sig δ *ᵥ z = matInvSqrt Sig *ᵥ htrue Sig δ c := by
    unfold z
    exact PiPerp_mulVec_ztrue Sig δ hSig c
  have hy : matSqrt Sig *ᵥ (PiPerp Sig δ *ᵥ z) = htrue Sig δ c := by
    rw [hz]
    rw [Matrix.mulVec_mulVec, matSqrt_mul_matInvSqrt Sig hSig, Matrix.one_mulVec]
  rw [← hy]
  exact normSq_eq_matSqrt Sig hSig (PiPerp Sig δ *ᵥ z)

lemma dotProduct_muPerp_PiPerp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (ctrue w : Fin (m + n) → ℝ) :
    (muPerp Sig δ ctrue) ⬝ᵥ (PiPerp Sig δ *ᵥ w) = (muPerp Sig δ ctrue) ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_mulVec_transpose]
  have hsym := PiPerp_transpose Sig δ hSig hδ
  rw [hsym, PiPerp_mulVec_muPerp Sig δ hSig hδ ctrue, dotProduct_comm]

lemma htrue_eq_Pperp (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (c : Fin (m + n) → ℝ) :
    htrue Sig δ c = Pperp Sig δ *ᵥ c := rfl

lemma TH1_expansion (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (ctrue ε : Fin (m + n) → ℝ) :
    TH1 Sig δ (ctrue + ε)
      = normSq (muPerp Sig δ ctrue)
        + 2 * ((muPerp Sig δ ctrue) ⬝ᵥ (matInvSqrt Sig *ᵥ ε))
        + normSq (PiPerp Sig δ *ᵥ (matInvSqrt Sig *ᵥ ε)) := by
  rw [TH1_eq_normSq Sig δ hSig hδ]
  have hz : matInvSqrt Sig *ᵥ (ctrue + ε)
      = ztrue Sig ctrue + matInvSqrt Sig *ᵥ ε := by
    simp [ztrue, Matrix.mulVec_add]
  rw [hz]
  have hpi : PiPerp Sig δ *ᵥ (ztrue Sig ctrue + matInvSqrt Sig *ᵥ ε)
      = muPerp Sig δ ctrue + PiPerp Sig δ *ᵥ (matInvSqrt Sig *ᵥ ε) := by
    rw [Matrix.mulVec_add, PiPerp_mulVec_ztrue Sig δ hSig ctrue]
  rw [hpi]
  unfold normSq
  rw [dotProduct_add, add_dotProduct, add_dotProduct]
  have hcross : (muPerp Sig δ ctrue) ⬝ᵥ (PiPerp Sig δ *ᵥ (matInvSqrt Sig *ᵥ ε))
      = (muPerp Sig δ ctrue) ⬝ᵥ (matInvSqrt Sig *ᵥ ε) :=
    dotProduct_muPerp_PiPerp Sig δ hSig hδ ctrue (matInvSqrt Sig *ᵥ ε)
  have hcross2 : (PiPerp Sig δ *ᵥ (matInvSqrt Sig *ᵥ ε)) ⬝ᵥ (muPerp Sig δ ctrue)
      = (muPerp Sig δ ctrue) ⬝ᵥ (matInvSqrt Sig *ᵥ ε) := by
    rw [dotProduct_comm, hcross]
  rw [hcross, hcross2]
  ring

lemma htrue_zero_iff_muPerp_zero (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (ctrue : Fin (m + n) → ℝ) :
    htrue Sig δ ctrue = 0 ↔ muPerp Sig δ ctrue = 0 := by
  constructor
  · intro h
    unfold muPerp
    rw [h, Matrix.mulVec_zero]
  · intro h
    unfold muPerp at h
    have h' : matSqrt Sig *ᵥ (matInvSqrt Sig *ᵥ htrue Sig δ ctrue) = 0 := by
      rw [h, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, matSqrt_mul_matInvSqrt Sig hSig, Matrix.one_mulVec] at h'
    exact h'

lemma PiPerp_mulVec_orthogonal (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hδ : FullColumnRank δ)
    (hSig : Sig.PosDef) (v : Fin (m + n) → ℝ) :
    (PiPerp Sig δ *ᵥ v) ⬝ᵥ ((1 - PiPerp Sig δ) *ᵥ v) = 0 := by
  have hsym := PiPerp_transpose Sig δ hSig hδ
  have hidem := PiPerp_mul_self Sig δ hSig hδ
  have hvP : v ⬝ᵥ (PiPerp Sig δ *ᵥ v) = (PiPerp Sig δ *ᵥ v) ⬝ᵥ v := dotProduct_comm _ _
  have hPP : (PiPerp Sig δ *ᵥ v) ⬝ᵥ (PiPerp Sig δ *ᵥ v) = (PiPerp Sig δ *ᵥ v) ⬝ᵥ v := by
    calc
      (PiPerp Sig δ *ᵥ v) ⬝ᵥ (PiPerp Sig δ *ᵥ v)
          = v ⬝ᵥ ((PiPerp Sig δ)ᵀ *ᵥ (PiPerp Sig δ *ᵥ v)) :=
            dotProduct_mulVec_transpose (PiPerp Sig δ) v (PiPerp Sig δ *ᵥ v)
      _ = v ⬝ᵥ ((PiPerp Sig δ * PiPerp Sig δ) *ᵥ v) := by
            rw [hsym, Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (PiPerp Sig δ *ᵥ v) := by rw [hidem]
      _ = (PiPerp Sig δ *ᵥ v) ⬝ᵥ v := hvP
  calc
    (PiPerp Sig δ *ᵥ v) ⬝ᵥ ((1 - PiPerp Sig δ) *ᵥ v)
        = (PiPerp Sig δ *ᵥ v) ⬝ᵥ (v - PiPerp Sig δ *ᵥ v) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = (PiPerp Sig δ *ᵥ v) ⬝ᵥ v - (PiPerp Sig δ *ᵥ v) ⬝ᵥ (PiPerp Sig δ *ᵥ v) := by
          rw [dotProduct_sub]
    _ = 0 := by rw [hPP, sub_self]

end

end LeanProofs.Prop1
