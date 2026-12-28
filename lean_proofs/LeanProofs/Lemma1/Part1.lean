import LeanProofs.Lemma1.Defs

/-! # Lemma 1, Part 1: rank, positivity, and projector identities -/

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

/-- Injectivity (full column rank) of the augmented map `[δ; I]`. -/
lemma Atilde_mulVec_injective (δ : Matrix (Fin m) (Fin n) ℝ) :
    Function.Injective (Atilde δ).mulVec := by
  intro x y hxy
  have hzero : Atilde δ *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hy : ∀ j, x j - y j = 0 := by
    intro j
    have h1 := congr_fun hzero (Sum.inr j)
    rw [Atilde_mulVec] at h1
    simpa using h1
  exact sub_eq_zero.mp (funext hy)

lemma Atilde_rank (δ : Matrix (Fin m) (Fin n) ℝ) :
    (Atilde δ).rank = n := by
  rw [← Matrix.finrank_range_mulVecLin]
  rw [LinearMap.finrank_range_of_inj (Atilde_mulVec_injective δ)]
  simp

lemma inv_transpose_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) : (A⁻¹)ᵀ = A⁻¹ := by
  have hAt : Aᵀ = A := by
    have h := hA.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hmul_t : (A⁻¹)ᵀ * A = 1 := by
    have h := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, hAt, Matrix.transpose_one] at h
    exact h
  calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * (1 : Matrix k k ℝ) := by rw [Matrix.mul_one]
    _ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [hmul]
    _ = ((A⁻¹)ᵀ * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix k k ℝ) * A⁻¹ := by rw [hmul_t]
    _ = A⁻¹ := by rw [Matrix.one_mul]

/-- Transpose symmetry of `Stilde`. -/
lemma Stilde_transpose {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Stilde Sig Om)ᵀ = Stilde Sig Om := by
  unfold Stilde
  rw [fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  rw [inv_transpose_of_posDef hSig, inv_transpose_of_posDef hOm]

/-- Transpose symmetry of `Sigtilde`. -/
lemma Sigtilde_transpose {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Sigtilde Sig Om)ᵀ = Sigtilde Sig Om := by
  unfold Sigtilde
  rw [fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  have hSigT : Sigᵀ = Sig := by
    have h := hSig.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hOmT : Omᵀ = Om := by
    have h := hOm.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hSigT, hOmT]

lemma Ltilde_transpose (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Ltilde δ Sig Om)ᵀ = Ltilde δ Sig Om := by
  unfold Ltilde
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Stilde_transpose hSig hOm]
  simp only [Matrix.mul_assoc]

lemma dotProduct_Ltilde (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (Ltilde δ Sig Om *ᵥ x) =
      (δ *ᵥ x) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) + x ⬝ᵥ (Om⁻¹ *ᵥ x) := by
  rw [Ltilde_mulVec, dotProduct_add]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

lemma Ltilde_posDef (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Ltilde δ Sig Om).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Ltilde_transpose δ hSig hOm
  · intro x hx
    change 0 < x ⬝ᵥ (Ltilde δ Sig Om *ᵥ x)
    rw [dotProduct_Ltilde]
    have hnonneg : 0 ≤ (δ *ᵥ x) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) :=
      hSig.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hpos : 0 < x ⬝ᵥ (Om⁻¹ *ᵥ x) := hOm.inv.dotProduct_mulVec_pos hx
    linarith

lemma Ltilde_mul_inv (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Ltilde δ Sig Om * (Ltilde δ Sig Om)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (Ltilde δ Sig Om)
    ((Matrix.isUnit_iff_isUnit_det (Ltilde δ Sig Om)).mp (Ltilde_posDef δ hSig hOm).isUnit)

lemma Ltilde_inv_mul (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Ltilde δ Sig Om)⁻¹ * Ltilde δ Sig Om = 1 :=
  Matrix.nonsing_inv_mul (Ltilde δ Sig Om)
    ((Matrix.isUnit_iff_isUnit_det (Ltilde δ Sig Om)).mp (Ltilde_posDef δ hSig hOm).isUnit)

/-- Augmented least-squares minimizer. -/
def xStar (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  (Ltilde δ Sig Om)⁻¹ *ᵥ
    ((Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ ctilde c xhat))

/-- Augmented residual `h̃ = c̃ - A x*`. -/
def hHat (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) : Fin m ⊕ Fin n → ℝ :=
  ctilde c xhat - Atilde δ *ᵥ xStar δ c xhat Sig Om

/-- The augmented residual projector `P̃_⊥`. -/
def Ptilde (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  1 - Atilde δ * ((Ltilde δ Sig Om)⁻¹ * ((Atilde δ)ᵀ * Stilde Sig Om))

/-- The whitened design matrix `W = Σ̃^{-1/2} A`. -/
def W (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
  Rtilde Sig Om * Atilde δ

/-- The orthogonal projector `Q = W (Wᵀ W)⁻¹ Wᵀ`. -/
def Qtilde (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ)

/-- The orthogonal projector onto `im(W)ᗮ`. -/
def PiPerp (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  1 - Qtilde δ Sig Om

/-- The unconstrained value `T_{H^1}` at its unique minimizer. -/
def TH1 (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  J δ c xhat Sig Om (xStar δ c xhat Sig Om)

lemma Ltilde_mulVec_xStar (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {Om : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Ltilde δ Sig Om *ᵥ xStar δ c xhat Sig Om =
      δᵀ *ᵥ (Sig⁻¹ *ᵥ c) + Om⁻¹ *ᵥ xhat := by
  unfold xStar
  rw [Matrix.mulVec_mulVec, Ltilde_mul_inv δ hSig hOm, Matrix.one_mulVec]
  exact Atilde_transpose_Stilde_ctilde δ c xhat Sig Om

lemma hHat_eq_Ptilde_mulVec (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) :
    hHat δ c xhat Sig Om = Ptilde δ Sig Om *ᵥ ctilde c xhat := by
  unfold hHat Ptilde xStar
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  simp only [Matrix.mulVec_mulVec]

lemma Ptilde_mul_Atilde (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Ptilde δ Sig Om * Atilde δ = 0 := by
  unfold Ptilde
  rw [Matrix.sub_mul, Matrix.one_mul]
  have h : Atilde δ * ((Ltilde δ Sig Om)⁻¹ * ((Atilde δ)ᵀ * Stilde Sig Om)) * Atilde δ
      = Atilde δ * ((Ltilde δ Sig Om)⁻¹ * Ltilde δ Sig Om) := by
    unfold Ltilde
    simp only [Matrix.mul_assoc]
  rw [h, Ltilde_inv_mul δ hSig hOm, Matrix.mul_one, sub_self]

lemma Ptilde_mul_Ptilde (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Ptilde δ Sig Om * Ptilde δ Sig Om = Ptilde δ Sig Om := by
  let Y : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
    (Ltilde δ Sig Om)⁻¹ * ((Atilde δ)ᵀ * Stilde Sig Om)
  let X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Atilde δ * Y
  have hXX : X * X = X := by
    have hXA : X * Atilde δ = Atilde δ := by
      have h := Ptilde_mul_Atilde δ hSig hOm
      change (1 - X) * Atilde δ = 0 at h
      rw [Matrix.sub_mul, Matrix.one_mul] at h
      exact (sub_eq_zero.mp h).symm
    calc X * X = X * (Atilde δ * Y) := rfl
      _ = (X * Atilde δ) * Y := (Matrix.mul_assoc X (Atilde δ) Y).symm
      _ = Atilde δ * Y := by rw [hXA]
      _ = X := rfl
  change (1 - X) * (1 - X) = 1 - X
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hXX]
  abel

lemma Atilde_transpose_Stilde_hHat (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {Om : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ hHat δ c xhat Sig Om) = 0 := by
  calc (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ hHat δ c xhat Sig Om)
      = (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ ctilde c xhat) -
          (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ (Atilde δ *ᵥ xStar δ c xhat Sig Om)) := by
        rw [hHat, Matrix.mulVec_sub, Matrix.mulVec_sub]
    _ = (δᵀ *ᵥ (Sig⁻¹ *ᵥ c) + Om⁻¹ *ᵥ xhat) -
          Ltilde δ Sig Om *ᵥ xStar δ c xhat Sig Om := by
        rw [Atilde_transpose_Stilde_ctilde]
        congr 1
        unfold Ltilde
        rw [Matrix.mul_assoc]
        simp only [Matrix.mulVec_mulVec]
    _ = 0 := by
        rw [Ltilde_mulVec_xStar δ c xhat hSig hOm, sub_self]

lemma J_decomposition (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ)
    (hSig : Sig.PosDef) (hOm : Om.PosDef) (x : Fin n → ℝ) :
    J δ c xhat Sig Om x =
      J δ c xhat Sig Om (xStar δ c xhat Sig Om) +
        (Atilde δ *ᵥ (x - xStar δ c xhat Sig Om)) ⬝ᵥ
          (Stilde Sig Om *ᵥ (Atilde δ *ᵥ (x - xStar δ c xhat Sig Om))) := by
  let y : Fin m ⊕ Fin n → ℝ := Atilde δ *ᵥ (x - xStar δ c xhat Sig Om)
  let h : Fin m ⊕ Fin n → ℝ := hHat δ c xhat Sig Om
  have hnormal : (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ h) = 0 :=
    Atilde_transpose_Stilde_hHat δ c xhat hSig hOm
  have hdiff : Atilde δ *ᵥ x - ctilde c xhat = y - h := by
    change Atilde δ *ᵥ x - ctilde c xhat =
      Atilde δ *ᵥ (x - xStar δ c xhat Sig Om) -
        (ctilde c xhat - Atilde δ *ᵥ xStar δ c xhat Sig Om)
    rw [Matrix.mulVec_sub]
    abel
  have hxs : Atilde δ *ᵥ xStar δ c xhat Sig Om - ctilde c xhat = -h := by
    change Atilde δ *ᵥ xStar δ c xhat Sig Om - ctilde c xhat =
      -(ctilde c xhat - Atilde δ *ᵥ xStar δ c xhat Sig Om)
    abel
  have hcross : y ⬝ᵥ (Stilde Sig Om *ᵥ h) = 0 := by
    have := congrArg (fun v => (x - xStar δ c xhat Sig Om) ⬝ᵥ v) hnormal
    rw [Matrix.dotProduct_transpose_mulVec] at this
    have hcomm : y ⬝ᵥ (Stilde Sig Om *ᵥ h) =
        (Stilde Sig Om *ᵥ h) ⬝ᵥ y := dotProduct_comm _ _
    rw [hcomm]
    simpa only [dotProduct_zero] using this
  have hcross' : h ⬝ᵥ (Stilde Sig Om *ᵥ y) = 0 := by
    have hS := Stilde_transpose (Sig := Sig) (Om := Om) hSig hOm
    rw [← hS, Matrix.dotProduct_transpose_mulVec]
    exact hcross
  rw [J_eq_augmented, J_eq_augmented, hdiff, hxs]
  change (y - h) ⬝ᵥ (Stilde Sig Om *ᵥ (y - h)) =
      (-h) ⬝ᵥ (Stilde Sig Om *ᵥ (-h)) + y ⬝ᵥ (Stilde Sig Om *ᵥ y)
  have hneg : (-h) ⬝ᵥ (Stilde Sig Om *ᵥ (-h)) =
      h ⬝ᵥ (Stilde Sig Om *ᵥ h) := by
    rw [Matrix.mulVec_neg, neg_dotProduct_neg]
  rw [hneg, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hcross, hcross']
  abel


lemma TH1_eq_hHat_quadratic (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) :
    TH1 δ c xhat Sig Om =
      hHat δ c xhat Sig Om ⬝ᵥ (Stilde Sig Om *ᵥ hHat δ c xhat Sig Om) := by
  unfold TH1
  rw [J_eq_augmented]
  have hdiff : Atilde δ *ᵥ xStar δ c xhat Sig Om - ctilde c xhat =
      -hHat δ c xhat Sig Om := by
    unfold hHat
    abel
  rw [hdiff, Matrix.mulVec_neg, neg_dotProduct_neg]

lemma Rtilde_transpose (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    (Rtilde Sig Om)ᵀ = Rtilde Sig Om := by
  unfold Rtilde
  rw [fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  rw [matInvSqrt_transpose, matInvSqrt_transpose]

lemma Rtilde_mul_self {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Rtilde Sig Om * Rtilde Sig Om = Stilde Sig Om := by
  unfold Rtilde Stilde
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [matInvSqrt_mul_self Sig hSig, matInvSqrt_mul_self Om hOm]

lemma Rtilde_mul_Sqrttilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Rtilde Sig Om * Sqrttilde Sig Om = 1 := by
  unfold Rtilde Sqrttilde
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [matInvSqrt_mul_matSqrt Sig hSig, matInvSqrt_mul_matSqrt Om hOm]
  simp

lemma Sqrttilde_mul_Rtilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Sqrttilde Sig Om * Rtilde Sig Om = 1 := by
  unfold Rtilde Sqrttilde
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [matSqrt_mul_matInvSqrt Sig hSig, matSqrt_mul_matInvSqrt Om hOm]
  simp

lemma Stilde_mul_Sqrttilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Stilde Sig Om * Sqrttilde Sig Om = Rtilde Sig Om := by
  calc Stilde Sig Om * Sqrttilde Sig Om
      = (Rtilde Sig Om * Rtilde Sig Om) * Sqrttilde Sig Om := by
          rw [Rtilde_mul_self hSig hOm]
    _ = Rtilde Sig Om * (Rtilde Sig Om * Sqrttilde Sig Om) :=
          Matrix.mul_assoc _ _ _
    _ = Rtilde Sig Om := by rw [Rtilde_mul_Sqrttilde hSig hOm, Matrix.mul_one]

lemma W_transpose_mul_W (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (W δ Sig Om)ᵀ * W δ Sig Om = Ltilde δ Sig Om := by
  unfold W Ltilde
  rw [Matrix.transpose_mul, Rtilde_transpose]
  calc ((Atilde δ)ᵀ * Rtilde Sig Om) * (Rtilde Sig Om * Atilde δ)
      = (Atilde δ)ᵀ * (Rtilde Sig Om * Rtilde Sig Om) * Atilde δ := by
          simp only [Matrix.mul_assoc]
    _ = (Atilde δ)ᵀ * Stilde Sig Om * Atilde δ := by
          rw [Rtilde_mul_self hSig hOm]

lemma W_mulVec_injective (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Function.Injective (W δ Sig Om).mulVec := by
  intro x y hxy
  have hzero : W δ Sig Om *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hR : Rtilde Sig Om *ᵥ (Atilde δ *ᵥ (x - y)) = 0 := by
    rw [Matrix.mulVec_mulVec]
    simpa only [W] using hzero
  have hA : Atilde δ *ᵥ (x - y) = 0 := by
    have h := congrArg (fun v => Sqrttilde Sig Om *ᵥ v) hR
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
      Sqrttilde_mul_Rtilde hSig hOm, Matrix.one_mulVec] at h
    exact h
  have h0 : Atilde δ *ᵥ (x - y) = Atilde δ *ᵥ 0 := by simpa using hA
  have hsub := Atilde_mulVec_injective δ h0
  exact sub_eq_zero.mp hsub

lemma W_rank (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (W δ Sig Om).rank = n := by
  rw [← Matrix.finrank_range_mulVecLin]
  rw [LinearMap.finrank_range_of_inj (W_mulVec_injective δ hSig hOm)]
  simp

lemma WtW_posDef (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    ((W δ Sig Om)ᵀ * W δ Sig Om).PosDef := by
  rw [W_transpose_mul_W δ hSig hOm]
  exact Ltilde_posDef δ hSig hOm

lemma WtW_mul_inv (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    ((W δ Sig Om)ᵀ * W δ Sig Om) * ((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (WtW_posDef δ hSig hOm).isUnit)

lemma WtW_inv_mul (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    ((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * ((W δ Sig Om)ᵀ * W δ Sig Om) = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (WtW_posDef δ hSig hOm).isUnit)

lemma WtW_inv_transpose (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹)ᵀ =
      ((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ :=
  inv_transpose_of_posDef (WtW_posDef δ hSig hOm)

lemma Qtilde_mul_W (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Qtilde δ Sig Om * W δ Sig Om = W δ Sig Om := by
  unfold Qtilde
  calc W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ) *
        W δ Sig Om
      = W δ Sig Om * ((((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ) *
          W δ Sig Om) := Matrix.mul_assoc _ _ _
    _ = W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ *
          ((W δ Sig Om)ᵀ * W δ Sig Om)) := by rw [Matrix.mul_assoc]
    _ = W δ Sig Om := by rw [WtW_inv_mul δ hSig hOm, Matrix.mul_one]

lemma Qtilde_transpose (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Qtilde δ Sig Om)ᵀ = Qtilde δ Sig Om := by
  unfold Qtilde
  calc (W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ))ᵀ
      = (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ)ᵀ *
          (W δ Sig Om)ᵀ := Matrix.transpose_mul _ _
    _ = ((W δ Sig Om)ᵀ)ᵀ * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹)ᵀ *
          (W δ Sig Om)ᵀ := by rw [Matrix.transpose_mul]
    _ = W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹)ᵀ * (W δ Sig Om)ᵀ := by
          simp only [Matrix.transpose_transpose]
    _ = W δ Sig Om * ((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ := by
          rw [WtW_inv_transpose δ hSig hOm]
    _ = W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ) := by
          simp only [Matrix.mul_assoc]

lemma Qtilde_mul_Qtilde (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Qtilde δ Sig Om * Qtilde δ Sig Om = Qtilde δ Sig Om := by
  let B : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
    ((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ
  have hQW : W δ Sig Om * B * W δ Sig Om = W δ Sig Om := by
    simpa only [B, Qtilde] using Qtilde_mul_W δ hSig hOm
  change (W δ Sig Om * B) * (W δ Sig Om * B) = W δ Sig Om * B
  rw [← Matrix.mul_assoc (W δ Sig Om * B) (W δ Sig Om) B, hQW]

lemma PiPerp_transpose (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (PiPerp δ Sig Om)ᵀ = PiPerp δ Sig Om := by
  unfold PiPerp
  rw [Matrix.transpose_sub, Matrix.transpose_one, Qtilde_transpose δ hSig hOm]

lemma PiPerp_mul_PiPerp (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    PiPerp δ Sig Om * PiPerp δ Sig Om = PiPerp δ Sig Om := by
  unfold PiPerp
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Qtilde_mul_Qtilde δ hSig hOm]
  abel

lemma PiPerp_mul_W (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    PiPerp δ Sig Om * W δ Sig Om = 0 := by
  unfold PiPerp
  rw [Matrix.sub_mul, Matrix.one_mul, Qtilde_mul_W δ hSig hOm, sub_self]


lemma dotProduct_sum_elim (a a' : Fin m → ℝ) (b b' : Fin n → ℝ) :
    Sum.elim a b ⬝ᵥ Sum.elim a' b' = a ⬝ᵥ a' + b ⬝ᵥ b' := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma dotProduct_Sigtilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (x : Fin m ⊕ Fin n → ℝ) :
    x ⬝ᵥ (Sigtilde Sig Om *ᵥ x) =
      upper x ⬝ᵥ (Sig *ᵥ upper x) + lower x ⬝ᵥ (Om *ᵥ lower x) := by
  calc x ⬝ᵥ (Sigtilde Sig Om *ᵥ x)
      = Sum.elim (upper x) (lower x) ⬝ᵥ
          (Sigtilde Sig Om *ᵥ Sum.elim (upper x) (lower x)) := by
          rw [sum_elim_upper_lower]
    _ = Sum.elim (upper x) (lower x) ⬝ᵥ
          Sum.elim (Sig *ᵥ upper x) (Om *ᵥ lower x) := by
          rw [Sigtilde_mulVec]
          simp only [upper_elim, lower_elim]
    _ = upper x ⬝ᵥ (Sig *ᵥ upper x) + lower x ⬝ᵥ (Om *ᵥ lower x) :=
          dotProduct_sum_elim _ _ _ _

lemma Sigtilde_posDef {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Sigtilde Sig Om).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Sigtilde_transpose hSig hOm
  · intro x hx
    change 0 < x ⬝ᵥ (Sigtilde Sig Om *ᵥ x)
    rw [dotProduct_Sigtilde]
    by_cases hu : upper x = 0
    · have hl : lower x ≠ 0 := by
        intro hl
        apply hx
        funext i
        cases i with
        | inl r => exact congr_fun hu r
        | inr s => exact congr_fun hl s
      have hSig_nn : 0 ≤ upper x ⬝ᵥ (Sig *ᵥ upper x) := by
        rw [hu]; simp
      have hOm_pos : 0 < lower x ⬝ᵥ (Om *ᵥ lower x) := hOm.dotProduct_mulVec_pos hl
      linarith
    · have hSig_pos : 0 < upper x ⬝ᵥ (Sig *ᵥ upper x) := hSig.dotProduct_mulVec_pos hu
      have hOm_nn : 0 ≤ lower x ⬝ᵥ (Om *ᵥ lower x) :=
        hOm.posSemidef.dotProduct_mulVec_nonneg _
      linarith

lemma Sigtilde_mul_Stilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Sigtilde Sig Om * Stilde Sig Om = 1 := by
  unfold Sigtilde Stilde
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.mul_nonsing_inv Sig ((Matrix.isUnit_iff_isUnit_det Sig).mp hSig.isUnit),
    Matrix.mul_nonsing_inv Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm.isUnit)]
  simp

lemma Stilde_mul_Sigtilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Stilde Sig Om * Sigtilde Sig Om = 1 := by
  unfold Sigtilde Stilde
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.nonsing_inv_mul Sig ((Matrix.isUnit_iff_isUnit_det Sig).mp hSig.isUnit),
    Matrix.nonsing_inv_mul Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm.isUnit)]
  simp

lemma Stilde_eq_inv_Sigtilde {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Stilde Sig Om = (Sigtilde Sig Om)⁻¹ :=
  (Matrix.inv_eq_right_inv (Sigtilde_mul_Stilde (Sig := Sig) (Om := Om) hSig hOm)).symm

lemma PiPerp_orthogonal_W (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef)
    (y : Fin m ⊕ Fin n → ℝ) (z : Fin n → ℝ) :
    (PiPerp δ Sig Om *ᵥ y) ⬝ᵥ (W δ Sig Om *ᵥ z) = 0 := by
  have hPW : PiPerp δ Sig Om * W δ Sig Om = 0 := PiPerp_mul_W δ hSig hOm
  have hPT : (PiPerp δ Sig Om)ᵀ = PiPerp δ Sig Om := PiPerp_transpose δ hSig hOm
  calc (PiPerp δ Sig Om *ᵥ y) ⬝ᵥ (W δ Sig Om *ᵥ z)
      = (W δ Sig Om *ᵥ z) ⬝ᵥ (PiPerp δ Sig Om *ᵥ y) := dotProduct_comm _ _
    _ = y ⬝ᵥ (PiPerp δ Sig Om)ᵀ *ᵥ (W δ Sig Om *ᵥ z) := by
          rw [Matrix.dotProduct_transpose_mulVec]
    _ = y ⬝ᵥ PiPerp δ Sig Om *ᵥ (W δ Sig Om *ᵥ z) := by rw [hPT]
    _ = 0 := by
          rw [Matrix.mulVec_mulVec, hPW, Matrix.zero_mulVec, dotProduct_zero]

lemma PiPerp_rank (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (PiPerp δ Sig Om).rank = m := by
  set P := PiPerp δ Sig Om
  set Q := Qtilde δ Sig Om
  set Wm := W δ Sig Om
  have hP_eq : P = 1 - Q := rfl
  have hQW : Q * Wm = Wm := Qtilde_mul_W δ hSig hOm
  have hPW : P * Wm = 0 := PiPerp_mul_W δ hSig hOm
  have hker_range : LinearMap.ker (P.mulVecLin) = LinearMap.range (Wm.mulVecLin) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_range]
      rw [LinearMap.mem_ker] at hx
      have hPx : P *ᵥ x = 0 := by simpa [Matrix.mulVecLin_apply] using hx
      have hQx : Q *ᵥ x = x := by
        have h1 : (1 - Q) *ᵥ x = 0 := by
          simpa [hP_eq] using hPx
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
        exact (sub_eq_zero.mp h1).symm
      refine ⟨(((Wm)ᵀ * Wm)⁻¹ * (Wm)ᵀ) *ᵥ x, ?_⟩
      have hQexpand : Q *ᵥ x = Wm *ᵥ ((((Wm)ᵀ * Wm)⁻¹ * (Wm)ᵀ) *ᵥ x) := by
        have hQdef : Q = Wm * (((Wm)ᵀ * Wm)⁻¹ * (Wm)ᵀ) := rfl
        rw [hQdef, ← Matrix.mulVec_mulVec]
      exact hQexpand.symm.trans hQx
    · intro x hx
      rw [LinearMap.mem_range] at hx
      obtain ⟨z, rfl⟩ := hx
      rw [LinearMap.mem_ker]
      have hz : P *ᵥ (Wm *ᵥ z) = 0 := by
        rw [Matrix.mulVec_mulVec, hPW, Matrix.zero_mulVec]
      simpa [Matrix.mulVecLin_apply] using hz
  have hker : Module.finrank ℝ (LinearMap.ker P.mulVecLin) = n := by
    rw [hker_range, Matrix.finrank_range_mulVecLin]
    exact W_rank δ hSig hOm
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Matrix.finrank_range_mulVecLin P, hker,
    Module.finrank_fintype_fun_eq_card] at hrn
  simp only [Fintype.card_sum, Fintype.card_fin] at hrn
  omega


lemma Ltilde_sub_Om_inv_posSemidef (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Ltilde δ Sig Om - Om⁻¹).PosSemidef := by
  have hEq : Ltilde δ Sig Om - Om⁻¹ = δᵀ * Sig⁻¹ * δ := by
    rw [Ltilde_eq, add_sub_cancel_right]
  rw [hEq]
  have h := hSig.inv.posSemidef.conjTranspose_mul_mul_same (B := δ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

lemma Rtilde_mul_Ptilde_mul_Sqrttilde (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    Rtilde Sig Om * Ptilde δ Sig Om * Sqrttilde Sig Om = PiPerp δ Sig Om := by
  let R := Rtilde Sig Om
  let A := Atilde δ
  let S := Stilde Sig Om
  let Sqrt := Sqrttilde Sig Om
  have hRS : R * Sqrt = 1 := Rtilde_mul_Sqrttilde hSig hOm
  have hRA : R * A = W δ Sig Om := rfl
  have hSS : S * Sqrt = R := Stilde_mul_Sqrttilde hSig hOm
  have hAR : Aᵀ * R = (W δ Sig Om)ᵀ := by
    change Aᵀ * (Rtilde Sig Om) = (Rtilde Sig Om * A)ᵀ
    rw [Matrix.transpose_mul, Rtilde_transpose]
  have hLw : (W δ Sig Om)ᵀ * W δ Sig Om = Ltilde δ Sig Om :=
    W_transpose_mul_W δ hSig hOm
  have hLinv : (Ltilde δ Sig Om)⁻¹ = ((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ := by
    rw [hLw]
  change R * (1 - A * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S))) * Sqrt =
    1 - W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ)
  have hTerm : R * (A * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S))) * Sqrt =
      (W δ Sig Om) * ((((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ)) := by
    calc R * (A * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S))) * Sqrt
        = (R * A) * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S)) * Sqrt := by
            simp only [Matrix.mul_assoc]
      _ = (W δ Sig Om) * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * (S * Sqrt))) := by
            rw [hRA]
            simp only [Matrix.mul_assoc]
      _ = (W δ Sig Om) * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (Aᵀ * R)) := by
            rw [hSS, hLinv]
      _ = (W δ Sig Om) * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ) := by
            rw [hAR]
  calc R * (1 - A * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S))) * Sqrt
      = (R - R * (A * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S)))) * Sqrt := by
          rw [Matrix.mul_sub, Matrix.mul_one]
    _ = R * Sqrt - R * (A * ((Ltilde δ Sig Om)⁻¹ * (Aᵀ * S))) * Sqrt := by
          rw [Matrix.sub_mul]
    _ = 1 - W δ Sig Om * (((W δ Sig Om)ᵀ * W δ Sig Om)⁻¹ * (W δ Sig Om)ᵀ) := by
          rw [hTerm, hRS]

end

end LeanProofs.Lemma1
