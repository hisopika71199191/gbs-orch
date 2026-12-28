import Mathlib
import LeanProofs.Theorem1.Basic

/-! # Proposition 2 algebraic core

Euclidean norms, spectral data for symmetric matrices, the whitened Laplacian
`\bar L = D^{-1/2} L D^{-1/2}`, the contraction matrix `M = 1 - \eta \bar L`,
and the purely algebraic parts of Part 2 (kernel equivalence, orthogonality,
projection onto the kernel, and the primal disagreement recursion).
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
open scoped Matrix BigOperators
open LeanProofs.Theorem1

namespace LeanProofs.Prop2

noncomputable section

/-! ## Euclidean norm and dot product -/

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def e2 {n : ℕ} (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x

/-- Euclidean norm on `Fin n → ℝ`. -/
def enorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (e2 x)

lemma e2_eq_sum {n : ℕ} (x : Fin n → ℝ) : e2 x = ∑ i, x i * x i := rfl

lemma e2_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) : e2 x = ∑ i, (x i) ^ 2 := by
  unfold e2 dotProduct
  exact Finset.sum_congr rfl fun i _ => by ring

lemma e2_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ e2 x := by
  rw [e2_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

@[simp] lemma e2_zero {n : ℕ} : e2 (0 : Fin n → ℝ) = 0 := by
  simp [e2]

lemma e2_eq_zero {n : ℕ} {x : Fin n → ℝ} : e2 x = 0 ↔ x = 0 := by
  unfold e2
  exact dotProduct_self_eq_zero

lemma enorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ enorm x := Real.sqrt_nonneg _

lemma enorm_sq {n : ℕ} (x : Fin n → ℝ) : enorm x ^ 2 = e2 x := by
  unfold enorm
  exact Real.sq_sqrt (e2_nonneg x)

@[simp] lemma enorm_zero {n : ℕ} : enorm (0 : Fin n → ℝ) = 0 := by
  unfold enorm e2
  simp

lemma enorm_eq_zero {n : ℕ} {x : Fin n → ℝ} : enorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : e2 x = 0 := by
      have := congrArg (fun t : ℝ => t ^ 2) h
      simpa [enorm_sq] using this
    exact e2_eq_zero.mp hsq
  · intro h
    subst h
    simp

lemma enorm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < enorm x :=
  lt_of_le_of_ne (enorm_nonneg x) (by
    intro h
    exact hx (enorm_eq_zero.mp h.symm))

lemma e2_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : e2 (a • x) = a ^ 2 * e2 x := by
  rw [e2_eq_sum_sq, e2_eq_sum_sq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, mul_pow]

lemma enorm_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    enorm (a • x) = |a| * enorm x := by
  unfold enorm
  rw [e2_smul]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma e2_neg {n : ℕ} (x : Fin n → ℝ) : e2 (-x) = e2 x := by
  rw [e2_eq_sum_sq, e2_eq_sum_sq]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma enorm_neg {n : ℕ} (x : Fin n → ℝ) : enorm (-x) = enorm x := by
  unfold enorm
  rw [e2_neg]

/-- Cauchy–Schwarz inequality for the dot product. -/
lemma abs_dot_le_enorm_mul_enorm {n : ℕ} (x y : Fin n → ℝ) :
    |x ⬝ᵥ y| ≤ enorm x * enorm y := by
  have hsum : (x ⬝ᵥ y) ^ 2 ≤ e2 x * e2 y := by
    rw [e2_eq_sum_sq, e2_eq_sum_sq]
    simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h2 : |x ⬝ᵥ y| ^ 2 ≤ (enorm x * enorm y) ^ 2 := by
    rw [sq_abs, mul_pow, enorm_sq, enorm_sq]
    exact hsum
  have hR : 0 ≤ enorm x * enorm y :=
    mul_nonneg (enorm_nonneg x) (enorm_nonneg y)
  have hsqrt := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (abs_nonneg (x ⬝ᵥ y)), Real.sqrt_sq hR] at hsqrt

lemma dot_le_enorm_mul_enorm {n : ℕ} (x y : Fin n → ℝ) :
    x ⬝ᵥ y ≤ enorm x * enorm y :=
  (le_abs_self _).trans (abs_dot_le_enorm_mul_enorm x y)

lemma neg_dot_le_enorm_mul_enorm {n : ℕ} (x y : Fin n → ℝ) :
    -(x ⬝ᵥ y) ≤ enorm x * enorm y := by
  exact (neg_le_abs (x ⬝ᵥ y)).trans (abs_dot_le_enorm_mul_enorm x y)

lemma e2_add_eq {n : ℕ} (x y : Fin n → ℝ) :
    e2 (x + y) = e2 x + 2 * (x ⬝ᵥ y) + e2 y := by
  rw [e2_eq_sum_sq (x + y), e2_eq_sum_sq x, e2_eq_sum_sq y,
    show x ⬝ᵥ y = ∑ i, x i * y i from rfl]
  simp only [Pi.add_apply]
  have h : ∀ i, (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma enorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    enorm (x + y) ≤ enorm x + enorm y := by
  have hdot : x ⬝ᵥ y ≤ enorm x * enorm y := dot_le_enorm_mul_enorm x y
  have hsq : e2 (x + y) ≤ (enorm x + enorm y) ^ 2 := by
    rw [e2_add_eq]
    have hx := enorm_sq x
    have hy := enorm_sq y
    nlinarith [hdot, hx, hy]
  have hR : 0 ≤ enorm x + enorm y := add_nonneg (enorm_nonneg x) (enorm_nonneg y)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hR] at hsqrt
  simpa [enorm] using hsqrt

lemma enorm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    enorm (x - y) ≤ enorm x + enorm y := by
  simpa [sub_eq_add_neg, enorm_neg] using enorm_add_le x (-y)

lemma enorm_sub_rev_le {n : ℕ} (x y : Fin n → ℝ) :
    enorm x - enorm y ≤ enorm (x - y) := by
  have h : x = (x - y) + y := by abel
  have h1 := enorm_add_le (x - y) y
  rw [← h] at h1
  linarith

/-- Helper: `(A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y)`. -/
lemma dot_mulVec_assoc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Orthogonal (transpose-inverse) invariance of the squared Euclidean norm. -/
lemma e2_mulVec_of_transpose_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin n → ℝ) : e2 (U *ᵥ x) = e2 x := by
  calc e2 (U *ᵥ x) = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := rfl
    _ = x ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ x)) := by
        rw [dot_mulVec_assoc]
    _ = x ⬝ᵥ ((Uᵀ * U) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ x := by rw [hU, Matrix.one_mulVec]
    _ = e2 x := rfl

lemma enorm_mulVec_of_transpose_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin n → ℝ) : enorm (U *ᵥ x) = enorm x := by
  unfold enorm
  rw [e2_mulVec_of_transpose_mul hU]

/-! ## `D`-norm, square roots -/

/-- The `D`-norm `sqrt (xᵀ D x)`. -/
def normD {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ (D *ᵥ x))

lemma normD_nonneg {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ normD D x := Real.sqrt_nonneg _

lemma normD_sq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (x : Fin n → ℝ) :
    normD D x ^ 2 = x ⬝ᵥ (D *ᵥ x) := by
  unfold normD
  exact Real.sq_sqrt (hD.posSemidef.dotProduct_mulVec_nonneg x)

lemma normD_eq_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {x : Fin n → ℝ} : normD D x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : x ⬝ᵥ (D *ᵥ x) = 0 := by
      have := congrArg (fun t : ℝ => t ^ 2) h
      simpa [normD_sq hD] using this
    by_contra hx
    exact ne_of_gt (hD.dotProduct_mulVec_pos hx) hsq
  · intro h
    subst h
    simp [normD]

lemma e2_matSqrt_mulVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (x : Fin n → ℝ) :
    e2 (matSqrt D *ᵥ x) = x ⬝ᵥ (D *ᵥ x) := by
  calc e2 (matSqrt D *ᵥ x)
      = (matSqrt D *ᵥ x) ⬝ᵥ (matSqrt D *ᵥ x) := rfl
    _ = x ⬝ᵥ ((matSqrt D)ᵀ *ᵥ (matSqrt D *ᵥ x)) := by rw [dot_mulVec_assoc]
    _ = x ⬝ᵥ (((matSqrt D)ᵀ * matSqrt D) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ ((matSqrt D * matSqrt D) *ᵥ x) := by rw [matSqrt_transpose]
    _ = x ⬝ᵥ (D *ᵥ x) := by rw [matSqrt_mul_self D hD.posSemidef]

lemma normD_eq_enorm_matSqrt {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (x : Fin n → ℝ) :
    normD D x = enorm (matSqrt D *ᵥ x) := by
  unfold normD enorm
  rw [e2_matSqrt_mulVec hD]

lemma enorm_matSqrt_eq_normD {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (x : Fin n → ℝ) :
    enorm (matSqrt D *ᵥ x) = normD D x :=
  (normD_eq_enorm_matSqrt hD x).symm

lemma normD_smul {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    normD D (a • x) = |a| * normD D x := by
  unfold normD
  have hdot : (a • x) ⬝ᵥ (D *ᵥ (a • x)) = a ^ 2 * (x ⬝ᵥ (D *ᵥ x)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdot, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma normD_add_le {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (x y : Fin n → ℝ) : normD D (x + y) ≤ normD D x + normD D y := by
  rw [normD_eq_enorm_matSqrt hD, normD_eq_enorm_matSqrt hD, normD_eq_enorm_matSqrt hD]
  rw [Matrix.mulVec_add]
  exact enorm_add_le _ _

/-! ## Matrix `L`, `\bar L`, spectral data -/

/-- `L = δᵀ Σ⁻¹ δ`, where `δ : (edges × vertices)`. -/
def Lmat {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  δᵀ * Sig⁻¹ * δ

/-- `\bar L = D^{-1/2} L D^{-1/2}`. -/
def LbarMat {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  matInvSqrt D * Lmat δ Sig * matInvSqrt D

/-- `M = 1 - η L`. -/
def Mmat {n : ℕ} (η : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - η • A

lemma transpose_inv_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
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
  calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [Matrix.mul_one]
    _ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [hmul]
    _ = ((A⁻¹)ᵀ * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) * A⁻¹ := by rw [hmul_t]
    _ = A⁻¹ := by rw [Matrix.one_mul]

lemma Lmat_transpose {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    (Lmat δ Sig)ᵀ = Lmat δ Sig := by
  unfold Lmat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_inv_of_posDef hSig]
  simp only [Matrix.mul_assoc]

lemma Lmat_dotProduct_mulVec {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Lmat δ Sig *ᵥ x) = (δ *ᵥ x) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) := by
  unfold Lmat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (dot_mulVec_assoc δ x (Sig⁻¹ *ᵥ (δ *ᵥ x))).symm

lemma Lmat_posSemidef {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    (Lmat δ Sig).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Lmat_transpose δ hSig
  · intro x
    rw [star_trivial, Lmat_dotProduct_mulVec]
    exact hSig.inv.posSemidef.dotProduct_mulVec_nonneg (δ *ᵥ x)

lemma LbarMat_transpose {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) :
    (LbarMat δ Sig D)ᵀ = LbarMat δ Sig D := by
  unfold LbarMat
  simp only [Matrix.transpose_mul, matInvSqrt_transpose, Lmat_transpose δ hSig,
    Matrix.mul_assoc]

lemma LbarMat_posSemidef {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) :
    (LbarMat δ Sig D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact LbarMat_transpose δ hSig hD
  · intro x
    rw [star_trivial]
    let u := matInvSqrt D *ᵥ x
    have hLbarx : LbarMat δ Sig D *ᵥ x =
        matInvSqrt D *ᵥ (Lmat δ Sig *ᵥ u) := by
      unfold LbarMat
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hx : x ⬝ᵥ (LbarMat δ Sig D *ᵥ x) = u ⬝ᵥ (Lmat δ Sig *ᵥ u) := by
      rw [hLbarx]
      calc x ⬝ᵥ (matInvSqrt D *ᵥ (Lmat δ Sig *ᵥ u))
          = x ⬝ᵥ ((matInvSqrt D)ᵀ *ᵥ (Lmat δ Sig *ᵥ u)) := by
              rw [matInvSqrt_transpose]
        _ = (matInvSqrt D *ᵥ x) ⬝ᵥ (Lmat δ Sig *ᵥ u) :=
              (dot_mulVec_assoc (matInvSqrt D) x (Lmat δ Sig *ᵥ u)).symm
    rw [hx]
    exact (Lmat_posSemidef δ hSig).dotProduct_mulVec_nonneg u

lemma LbarMat_isHermitian {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) :
    (LbarMat δ Sig D).IsHermitian :=
  (LbarMat_posSemidef δ hSig hD).isHermitian

/-! ## Spectral decomposition and eigenvalues -/

lemma spectral_decomp {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), ?_, ?_, ?_⟩
  · have hmem : ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) ∈ unitaryGroup (Fin n) ℝ :=
      hA.eigenvectorUnitary.property
    have hstar := Matrix.mem_unitaryGroup_iff.mp hmem
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hstar
  · have hmem : ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) ∈ unitaryGroup (Fin n) ℝ :=
      hA.eigenvectorUnitary.property
    have hstar := Matrix.mem_unitaryGroup_iff.mp hmem
    have hright : ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
        ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hstar
    have hdet : ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).det *
        (((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ).det = 1 := by
      have := congrArg Matrix.det hright
      simpa [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] using this
    have hunitdet : IsUnit ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).det :=
      IsUnit.of_mul_eq_one _ hdet
    have hunit : IsUnit ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hunitdet
    have hinv : ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ :=
      Matrix.inv_eq_right_inv hright
    calc ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ *
          ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
        = ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
          ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) := by rw [hinv]
      _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  · have hspec := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

/-- Smallest eigenvalue of a Hermitian matrix (as minimum of its eigenvalue list). -/
def eigMin {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
  (Finset.univ.image hA.eigenvalues).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Largest eigenvalue of a Hermitian matrix. -/
def eigMax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
  (Finset.univ.image hA.eigenvalues).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

lemma eigMin_le_eigenvalues {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : eigMin hA ≤ hA.eigenvalues i := by
  classical
  unfold eigMin
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma eigenvalues_le_eigMax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : hA.eigenvalues i ≤ eigMax hA := by
  classical
  unfold eigMax
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma exists_eigenvalue_eq_eigMin {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ∃ i, hA.eigenvalues i = eigMin hA := by
  classical
  unfold eigMin
  have hmem := Finset.min'_mem (Finset.univ.image hA.eigenvalues)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma exists_eigenvalue_eq_eigMax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ∃ i, hA.eigenvalues i = eigMax hA := by
  classical
  unfold eigMax
  have hmem := Finset.max'_mem (Finset.univ.image hA.eigenvalues)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Smallest eigenvalue defined via the matrix spectrum. -/
def lambda1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := sInf (spectrum ℝ A)

/-- Largest eigenvalue defined via the matrix spectrum. -/
def lambdamax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := sSup (spectrum ℝ A)

lemma lambda1_eq_eigMin {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : lambda1 A = eigMin hA := by
  classical
  unfold lambda1 eigMin
  rw [hA.spectrum_real_eq_range_eigenvalues]
  have hnonempty : (Set.range hA.eigenvalues).Nonempty := by
    letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
    exact ⟨hA.eigenvalues 0, ⟨0, rfl⟩⟩
  have hmem_min : eigMin hA ∈ Set.range hA.eigenvalues := by
    have hmem := Finset.min'_mem (Finset.univ.image hA.eigenvalues)
      (Finset.image_nonempty.mpr (by
        letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
        exact Finset.univ_nonempty))
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hbdd : BddBelow (Set.range hA.eigenvalues) := by
    refine ⟨eigMin hA, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact eigMin_le_eigenvalues hA i
  apply le_antisymm
  · apply csInf_le hbdd hmem_min
  · apply le_csInf hnonempty
    rintro _ ⟨i, rfl⟩
    exact eigMin_le_eigenvalues hA i

lemma lambdamax_eq_eigMax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : lambdamax A = eigMax hA := by
  classical
  unfold lambdamax eigMax
  rw [hA.spectrum_real_eq_range_eigenvalues]
  have hnonempty : (Set.range hA.eigenvalues).Nonempty := by
    letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
    exact ⟨hA.eigenvalues 0, ⟨0, rfl⟩⟩
  have hmem_max : eigMax hA ∈ Set.range hA.eigenvalues := by
    have hmem := Finset.max'_mem (Finset.univ.image hA.eigenvalues)
      (Finset.image_nonempty.mpr (by
        letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
        exact Finset.univ_nonempty))
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hbdd : BddAbove (Set.range hA.eigenvalues) := by
    refine ⟨eigMax hA, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact eigenvalues_le_eigMax hA i
  apply le_antisymm
  · apply csSup_le hnonempty
    rintro _ ⟨i, rfl⟩
    exact eigenvalues_le_eigMax hA i
  · apply le_csSup hbdd hmem_max

lemma lambda1_le_eigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : lambda1 A ≤ hA.eigenvalues i := by
  rw [lambda1_eq_eigMin hA]
  exact eigMin_le_eigenvalues hA i

lemma eigenvalue_le_lambdamax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) : hA.eigenvalues i ≤ lambdamax A := by
  rw [lambdamax_eq_eigMax hA]
  exact eigenvalues_le_eigMax hA i

lemma exists_eigenvalue_eq_lambda1 {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : ∃ i, hA.eigenvalues i = lambda1 A := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_eigMin hA
  exact ⟨i, hi.trans (lambda1_eq_eigMin hA).symm⟩

lemma lambda1_le_lambdamax {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : lambda1 A ≤ lambdamax A := by
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
  exact (lambda1_le_eigenvalue hA 0).trans (eigenvalue_le_lambdamax hA 0)

lemma lambda1_nonneg_of_posSemidef {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : 0 ≤ lambda1 A := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambda1 hA.isHermitian
  rw [← hi]
  exact hA.eigenvalues_nonneg i

lemma lambda1_pos_of_posDef {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : 0 < lambda1 A := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambda1 hA.isHermitian
  rw [← hi]
  exact hA.eigenvalues_pos i

/-! ## Rayleigh quotient bounds -/

lemma dot_diagonal_mulVec {n : ℕ} (d w : Fin n → ℝ) :
    w ⬝ᵥ (diagonal d *ᵥ w) = ∑ i, d i * (w i) ^ 2 := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

lemma quadratic_form_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x : Fin n → ℝ) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      x ⬝ᵥ (A *ᵥ x) =
        ∑ i, hA.eigenvalues i * ((Uᵀ *ᵥ x) i) ^ 2 ∧
      e2 x = ∑ i, ((Uᵀ *ᵥ x) i) ^ 2 := by
  obtain ⟨U, hUU, hUUt, hAeq⟩ := spectral_decomp hA
  let lam : Fin n → ℝ := hA.eigenvalues
  have hAeq' : A = U * diagonal lam * Uᵀ := hAeq
  refine ⟨U, hUU, hUUt, ?_, ?_⟩
  · let w := Uᵀ *ᵥ x
    have hx : U *ᵥ w = x := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hAx : A *ᵥ x = U *ᵥ (diagonal lam *ᵥ w) := by
      calc A *ᵥ x = (U * diagonal lam * Uᵀ) *ᵥ x := by rw [hAeq']
        _ = U *ᵥ (diagonal lam *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdot : x ⬝ᵥ (A *ᵥ x) = w ⬝ᵥ (diagonal lam *ᵥ w) := by
      rw [hAx, ← hx]
      calc (U *ᵥ w) ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ w))
          = w ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ (diagonal lam *ᵥ w))) := by rw [dot_mulVec_assoc]
        _ = w ⬝ᵥ ((Uᵀ * U) *ᵥ (diagonal lam *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ (diagonal lam *ᵥ w) := by rw [hUUt, Matrix.one_mulVec]
    rw [hdot, dot_diagonal_mulVec]
  · let w := Uᵀ *ᵥ x
    have hx : U *ᵥ w = x := by
      rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    calc e2 x = e2 (U *ᵥ w) := by rw [hx]
      _ = e2 w := e2_mulVec_of_transpose_mul hUUt w
      _ = ∑ i, (w i) ^ 2 := e2_eq_sum_sq w

lemma rayleigh_lower {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    lambda1 A * e2 x ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [lambda1_eq_eigMin hA]
  obtain ⟨U, hUU, hUUt, hquad, he2⟩ := quadratic_form_eq_sum hA x
  rw [he2, hquad]
  have hsum : ∑ i, eigMin hA * ((Uᵀ *ᵥ x) i) ^ 2 =
      eigMin hA * ∑ i, ((Uᵀ *ᵥ x) i) ^ 2 := by rw [Finset.mul_sum]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right (eigMin_le_eigenvalues hA i)
  exact sq_nonneg _

lemma rayleigh_upper {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ lambdamax A * e2 x := by
  rw [lambdamax_eq_eigMax hA]
  obtain ⟨U, hUU, hUUt, hquad, he2⟩ := quadratic_form_eq_sum hA x
  rw [he2, hquad]
  have hsum : ∑ i, eigMax hA * ((Uᵀ *ᵥ x) i) ^ 2 =
      eigMax hA * ∑ i, ((Uᵀ *ᵥ x) i) ^ 2 := by rw [Finset.mul_sum]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right (eigenvalues_le_eigMax hA i)
  exact sq_nonneg _

lemma posDef_of_lambda1_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hpos : 0 < lambda1 A) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA.isHermitian ?_
  intro x hx
  change 0 < x ⬝ᵥ (A *ᵥ x)
  have hlow := rayleigh_lower hA.isHermitian x
  have hx2 : 0 < e2 x := by
    have hne : e2 x ≠ 0 := by
      intro h0
      exact hx (e2_eq_zero.mp h0)
    exact lt_of_le_of_ne (e2_nonneg x) hne.symm
  nlinarith [mul_pos hpos hx2]

/-! ## Contraction of `M = 1 - η \bar L` -/

lemma e2_diagonal_mulVec {n : ℕ} (d w : Fin n → ℝ) :
    e2 (diagonal d *ᵥ w) = ∑ i, (d i) ^ 2 * (w i) ^ 2 := by
  rw [e2_eq_sum_sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

lemma enorm_diagonal_mulVec_le {n : ℕ} [NeZero n] (d w : Fin n → ℝ) {ρ : ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdρ : ∀ i, d i ≤ ρ) :
    enorm (diagonal d *ᵥ w) ≤ ρ * enorm w := by
  by_cases hρ : 0 ≤ ρ
  · have hsq : e2 (diagonal d *ᵥ w) ≤ (ρ * Real.sqrt (e2 w)) ^ 2 := by
      rw [e2_diagonal_mulVec, mul_pow, Real.sq_sqrt (e2_nonneg w), e2_eq_sum_sq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hdi := hd0 i
      have hle := hdρ i
      have hsq_le : (d i) ^ 2 ≤ ρ ^ 2 := by
        nlinarith [sq_nonneg (ρ - d i)]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (w i))
    have hR : 0 ≤ ρ * Real.sqrt (e2 w) := mul_nonneg hρ (Real.sqrt_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hR] at hsqrt
    simpa [enorm] using hsqrt
  · exfalso
    have hρneg : ρ < 0 := lt_of_not_ge hρ
    let i : Fin n := ⟨0, Nat.pos_of_neZero n⟩
    nlinarith [hd0 i, hdρ i]

/-- Spectral contraction: `‖M x‖ ≤ ρ ‖x‖` with `ρ = 1 - η λ₁`. -/
theorem enorm_Mmat_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : ℝ} (hη0 : 0 < η)
    (hηle : η * lambdamax A ≤ 1) (x : Fin n → ℝ) :
    enorm (Mmat η A *ᵥ x) ≤ (1 - η * lambda1 A) * enorm x := by
  obtain ⟨U, hUU, hUUt, hAeq⟩ := spectral_decomp hA
  let lam : Fin n → ℝ := hA.eigenvalues
  have hAeq' : A = U * diagonal lam * Uᵀ := hAeq
  let w := Uᵀ *ᵥ x
  have hx : x = U *ᵥ w := by
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hAx : A *ᵥ x = U *ᵥ (diagonal lam *ᵥ w) := by
    calc A *ᵥ x = (U * diagonal lam * Uᵀ) *ᵥ x := by rw [hAeq']
      _ = U *ᵥ (diagonal lam *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hM : Mmat η A *ᵥ x =
      U *ᵥ (diagonal (fun i => 1 - η * lam i) *ᵥ w) := by
    unfold Mmat
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAx]
    rw [hx, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    apply congrArg (fun v => U *ᵥ v)
    ext i
    simp [Matrix.mulVec_diagonal, Matrix.smul_mulVec, smul_eq_mul]
    ring
  rw [hM, enorm_mulVec_of_transpose_mul hUUt]
  have hw : enorm w = enorm x := by
    have h1 : e2 (U *ᵥ w) = e2 w := e2_mulVec_of_transpose_mul hUUt w
    have h2 : e2 (U *ᵥ w) = e2 x := by rw [hx]
    unfold enorm
    rw [← h1, h2]
  rw [← hw]
  apply enorm_diagonal_mulVec_le
  · intro i
    have hle : lam i ≤ lambdamax A := eigenvalue_le_lambdamax hA i
    have hηi : η * lam i ≤ 1 := (mul_le_mul_of_nonneg_left hle hη0.le).trans hηle
    linarith
  · intro i
    have hmin : lambda1 A ≤ lam i := lambda1_le_eigenvalue hA i
    have hmul : η * lambda1 A ≤ η * lam i :=
      mul_le_mul_of_nonneg_left hmin hη0.le
    linarith

/-! ## Boundary case `ρ = 0` -/

lemma Mmat_mulVec_eq_smul_of_eigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : ℝ} (hη0 : 0 < η) {i : Fin n} {x : Fin n → ℝ}
    (hx : x ≠ 0) (hAx : A *ᵥ x = hA.eigenvalues i • x) :
    Mmat η A *ᵥ x = (1 - η * hA.eigenvalues i) • x := by
  unfold Mmat
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAx]
  rw [smul_smul]
  calc x - (η * hA.eigenvalues i) • x
      = (1 : ℝ) • x - (η * hA.eigenvalues i) • x := by rw [one_smul]
    _ = (1 - η * hA.eigenvalues i) • x := by rw [sub_smul]

lemma exists_eigenvector_eq_of_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ e2 x = 1 ∧ A *ᵥ x = hA.eigenvalues i • x := by
  obtain ⟨U, hUU, hUUt, hAeq⟩ := spectral_decomp hA
  let lam : Fin n → ℝ := hA.eigenvalues
  have hAeq' : A = U * diagonal lam * Uᵀ := hAeq
  let w : Fin n → ℝ := Pi.single i 1
  refine ⟨U *ᵥ w, ?_, ?_, ?_⟩
  · intro h
    have hw : w = 0 := by
      have h0 : Uᵀ *ᵥ (U *ᵥ w) = 0 := by rw [h, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec] at h0
      exact h0
    have hval := congr_fun hw i
    simp [w] at hval
  · have hw : e2 w = 1 := by
      rw [e2_eq_sum_sq]
      simp [w, Pi.single_apply]
    rw [e2_mulVec_of_transpose_mul hUUt w, hw]
  · have hDw : diagonal lam *ᵥ w = lam i • w := by
      ext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i
      · subst hj
        simp [w, Pi.single_apply]
      · simp [w, Pi.single_apply, hj]
    have hinner : Uᵀ *ᵥ (U *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    calc A *ᵥ (U *ᵥ w) = (U * diagonal lam * Uᵀ) *ᵥ (U *ᵥ w) := by rw [hAeq']
      _ = U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ (U *ᵥ w))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (diagonal lam *ᵥ w) := by rw [hinner]
      _ = U *ᵥ (lam i • w) := by rw [hDw]
      _ = lam i • (U *ᵥ w) := by rw [Matrix.mulVec_smul]
      _ = hA.eigenvalues i • (U *ᵥ w) := rfl

/-- If `ρ = 0`, then `M = 0` and `\bar L = λ₁ I`. -/
theorem rho_eq_zero_iff_Mmat_zero {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {η : ℝ} (hη0 : 0 < η) (hηle : η * lambdamax A ≤ 1)
    (hlampos : 0 < lambda1 A) :
    1 - η * lambda1 A = 0 ↔ Mmat η A = 0 := by
  constructor
  · intro hρ
    have heta_lam : η * lambda1 A = 1 := by linarith
    have hlammax_eq : lambdamax A = lambda1 A := by
      have hle : lambda1 A ≤ lambdamax A := lambda1_le_lambdamax hA
      have hmul : η * lambdamax A ≤ η * lambda1 A := by
        rw [heta_lam]; exact hηle
      have : lambdamax A ≤ lambda1 A := by
        nlinarith [hη0]
      linarith
    have heig : ∀ i, hA.eigenvalues i = lambda1 A := by
      intro i
      apply le_antisymm
      · exact (eigenvalue_le_lambdamax hA i).trans hlammax_eq.le
      · exact lambda1_le_eigenvalue hA i
    obtain ⟨U, hUU, hUUt, hAeq⟩ := spectral_decomp hA
    let lam : Fin n → ℝ := hA.eigenvalues
    have hAeq' : A = U * diagonal lam * Uᵀ := hAeq
    have hdiag : diagonal lam = lambda1 A • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [lam, heig i]
      · simp [lam, hij]
    have hA_scalar : A = lambda1 A • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc A = U * diagonal lam * Uᵀ := hAeq'
        _ = U * (lambda1 A • 1) * Uᵀ := by rw [hdiag]
        _ = (U * (lambda1 A • 1)) * Uᵀ := rfl
        _ = (lambda1 A • (U * 1)) * Uᵀ := by rw [Matrix.mul_smul]
        _ = (lambda1 A • U) * Uᵀ := by rw [Matrix.mul_one]
        _ = lambda1 A • (U * Uᵀ) := by rw [Matrix.smul_mul]
        _ = lambda1 A • 1 := by rw [hUU]
    unfold Mmat
    rw [hA_scalar, smul_smul]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - (η * lambda1 A) • 1
        = (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (η * lambda1 A) • 1 := by
            rw [one_smul]
      _ = (1 - η * lambda1 A) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [sub_smul]
      _ = 0 := by rw [hρ, zero_smul]
  · intro hM
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambda1 hA
    obtain ⟨x, hxne, hxe2, hAx⟩ := exists_eigenvector_eq_of_eig hA i
    have hstep := Mmat_mulVec_eq_smul_of_eigenvalue hA hη0 hxne hAx
    rw [hi] at hstep
    rw [hM, Matrix.zero_mulVec] at hstep
    have hcoef : 1 - η * lambda1 A = 0 := by
      by_contra hc
      have hsmul : (1 - η * lambda1 A) • x ≠ 0 := by
        intro h0
        have := congrArg (fun v => (1 - η * lambda1 A)⁻¹ • v) h0
        simp only [smul_zero, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact hxne this
      exact hsmul hstep.symm
    exact hcoef

end

end LeanProofs.Prop2
