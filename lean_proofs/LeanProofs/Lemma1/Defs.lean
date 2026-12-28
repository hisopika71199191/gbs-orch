import Mathlib
import LeanProofs.Theorem1.Basic

/-! # Shared definitions and elementary block algebra for Lemma 1

We model the augmented problem on the finite index types `Fin m ⊕ Fin n`, where
`m` is the number of edges (constraints) and `n` is the number of internal
agents.  This makes the empty-dimensional cases `m = 0` and `n = 0` literal
specializations.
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
open scoped Matrix
open LeanProofs.Theorem1

namespace LeanProofs.Lemma1

noncomputable section

variable {m n : ℕ}

/-- The augmented matrix `[δ; I]`. -/
def Atilde (δ : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
  fun i j => Sum.elim (fun r => δ r j) (fun s => if s = j then (1 : ℝ) else 0) i

/-- The augmented vector `[c; xhat]`. -/
def ctilde (c : Fin m → ℝ) (xhat : Fin n → ℝ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim c xhat

/-- The block-diagonal matrix `diag(Σ⁻¹, Ω⁻¹)`. -/
def Stilde (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks Sig⁻¹ (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) Om⁻¹

/-- The block-diagonal matrix `diag(Σ, Ω)`. -/
def Sigtilde (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks Sig (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) Om

/-- Block-diagonal inverse square root `diag(Σ⁻¹ᐟ², Ω⁻¹ᐟ²)`. -/
def Rtilde (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks (matInvSqrt Sig) (0 : Matrix (Fin m) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin m) ℝ) (matInvSqrt Om)

/-- Block-diagonal square root `diag(Σ¹ᐟ², Ω¹ᐟ²)`. -/
def Sqrttilde (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks (matSqrt Sig) (0 : Matrix (Fin m) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin m) ℝ) (matSqrt Om)

/-- Upper (constraint) component of an augmented vector. -/
def upper (y : Fin m ⊕ Fin n → ℝ) : Fin m → ℝ := fun i => y (Sum.inl i)

/-- Lower (agent) component of an augmented vector. -/
def lower (y : Fin m ⊕ Fin n → ℝ) : Fin n → ℝ := fun j => y (Sum.inr j)

@[simp]
lemma upper_apply (y : Fin m ⊕ Fin n → ℝ) (i : Fin m) : upper y i = y (Sum.inl i) := rfl

@[simp]
lemma lower_apply (y : Fin m ⊕ Fin n → ℝ) (j : Fin n) : lower y j = y (Sum.inr j) := rfl

lemma sum_elim_upper_lower (y : Fin m ⊕ Fin n → ℝ) :
    Sum.elim (upper y) (lower y) = y := by
  funext i; cases i <;> rfl

@[simp]
lemma upper_elim (a : Fin m → ℝ) (b : Fin n → ℝ) :
    upper (Sum.elim a b) = a := rfl

@[simp]
lemma lower_elim (a : Fin m → ℝ) (b : Fin n → ℝ) :
    lower (Sum.elim a b) = b := rfl

@[simp]
lemma Atilde_mulVec (δ : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Atilde δ *ᵥ x = Sum.elim (δ *ᵥ x) x := by
  ext i
  cases i with
  | inl r =>
      simp [Atilde, mulVec, dotProduct]
  | inr s =>
      simp [Atilde, mulVec, dotProduct]

@[simp]
lemma Atilde_transpose_mulVec (δ : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m ⊕ Fin n → ℝ) :
    (Atilde δ)ᵀ *ᵥ y = δᵀ *ᵥ upper y + lower y := by
  ext j
  simp [Atilde, mulVec, dotProduct, upper, lower, Fintype.sum_sum_type,
    Matrix.transpose_apply, add_comm]

@[simp]
lemma Stilde_mulVec (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m ⊕ Fin n → ℝ) :
    Stilde Sig Om *ᵥ y = Sum.elim (Sig⁻¹ *ᵥ upper y) (Om⁻¹ *ᵥ lower y) := by
  unfold Stilde
  rw [fromBlocks_mulVec]
  ext i
  cases i <;> simp [upper, lower, Function.comp_def] <;> rfl

@[simp]
lemma Rtilde_mulVec (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m ⊕ Fin n → ℝ) :
    Rtilde Sig Om *ᵥ y =
      Sum.elim (matInvSqrt Sig *ᵥ upper y) (matInvSqrt Om *ᵥ lower y) := by
  unfold Rtilde
  rw [fromBlocks_mulVec]
  ext i
  cases i <;> simp [upper, lower, Function.comp_def] <;> rfl

@[simp]
lemma Sqrttilde_mulVec (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m ⊕ Fin n → ℝ) :
    Sqrttilde Sig Om *ᵥ y =
      Sum.elim (matSqrt Sig *ᵥ upper y) (matSqrt Om *ᵥ lower y) := by
  unfold Sqrttilde
  rw [fromBlocks_mulVec]
  ext i
  cases i <;> simp [upper, lower, Function.comp_def] <;> rfl

@[simp]
lemma Sigtilde_mulVec (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m ⊕ Fin n → ℝ) :
    Sigtilde Sig Om *ᵥ y = Sum.elim (Sig *ᵥ upper y) (Om *ᵥ lower y) := by
  unfold Sigtilde
  rw [fromBlocks_mulVec]
  ext i
  cases i <;> simp [upper, lower, Function.comp_def] <;> rfl

/-- The augmented normal matrix `L̃ = Aᵀ diag(Σ⁻¹, Ω⁻¹) A`. -/
def Ltilde (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Atilde δ)ᵀ * Stilde Sig Om * Atilde δ

lemma Ltilde_mulVec (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    Ltilde δ Sig Om *ᵥ x =
      δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) + Om⁻¹ *ᵥ x := by
  unfold Ltilde
  calc ((Atilde δ)ᵀ * Stilde Sig Om * Atilde δ) *ᵥ x
      = (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ (Atilde δ *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ Sum.elim (δ *ᵥ x) x) := by
          rw [Atilde_mulVec]
    _ = (Atilde δ)ᵀ *ᵥ Sum.elim (Sig⁻¹ *ᵥ (δ *ᵥ x)) (Om⁻¹ *ᵥ x) := by
          rw [Stilde_mulVec]
          simp [upper, lower]
    _ = δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) + Om⁻¹ *ᵥ x := by
          rw [Atilde_transpose_mulVec]
          simp [upper, lower]

lemma Ltilde_eq (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Ltilde δ Sig Om = δᵀ * Sig⁻¹ * δ + Om⁻¹ := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [Ltilde_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- The augmented right-hand side `Aᵀ diag(Σ⁻¹, Ω⁻¹) c̃ = δᵀ Σ⁻¹ c + Ω⁻¹ xhat`. -/
lemma Atilde_transpose_Stilde_ctilde (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) (xhat : Fin n → ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ ctilde c xhat) =
      δᵀ *ᵥ (Sig⁻¹ *ᵥ c) + Om⁻¹ *ᵥ xhat := by
  rw [Stilde_mulVec, Atilde_transpose_mulVec]
  simp [ctilde, upper, lower]

/-- The objective function for fixed `Σ`, `Ω`. -/
def J (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (xhat : Fin n → ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (δ *ᵥ x - c) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x - c)) +
    (x - xhat) ⬝ᵥ (Om⁻¹ *ᵥ (x - xhat))

lemma J_eq_augmented (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    J δ c xhat Sig Om x =
      (Atilde δ *ᵥ x - ctilde c xhat) ⬝ᵥ
        (Stilde Sig Om *ᵥ (Atilde δ *ᵥ x - ctilde c xhat)) := by
  rw [Atilde_mulVec, Stilde_mulVec]
  simp [J, ctilde, upper, lower, dotProduct, Fintype.sum_sum_type,
    mulVec, dotProduct, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]

end

end LeanProofs.Lemma1
