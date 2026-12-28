import LeanProofs.Lemma1.Part2

/-! # Lemma 1, Part 3: deterministic-edge limit -/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option maxHeartbeats 1200000

open Matrix Filter Topology
open scoped Matrix Topology
open LeanProofs.Theorem1

namespace LeanProofs.Lemma1

noncomputable section

variable {m n : ℕ}

/-- Objective for the constrained penalty (the `Ω`-quadratic part). -/
def Jconst {n : ℕ} (xhat : Fin n → ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (x - xhat) ⬝ᵥ (Om⁻¹ *ᵥ (x - xhat))

/-- Constraint covariance `K = δ Ω δᵀ`. -/
def Kedge (δ : Matrix (Fin m) (Fin n) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  δ * Om * δᵀ

/-- Residual vector `r = δ xhat - c`. -/
def rvec (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (xhat : Fin n → ℝ) :
    Fin m → ℝ :=
  δ *ᵥ xhat - c

/-- The KKT multiplier `λ = K† r`. -/
def lamEdge (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  psInv (Kedge δ Om) *ᵥ rvec δ c xhat

/-- The constrained minimizer `x^S = xhat - Ω δᵀ K† r`. -/
def xConstrained (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Om : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  xhat - Om *ᵥ (δᵀ *ᵥ lamEdge δ c xhat Om)

lemma Kedge_transpose {δ : Matrix (Fin m) (Fin n) ℝ}
    {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) :
    (Kedge δ Om)ᵀ = Kedge δ Om := by
  unfold Kedge
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hOmT : Omᵀ = Om := by
    have h := hOm.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hOmT]
  simp only [Matrix.mul_assoc]

lemma Kedge_posSemidef (δ : Matrix (Fin m) (Fin n) ℝ)
    {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) :
    (Kedge δ Om).PosSemidef := by
  have hEq : Kedge δ Om = (δ * matSqrt Om) * (δ * matSqrt Om)ᵀ := by
    unfold Kedge
    calc δ * Om * δᵀ
        = δ * (matSqrt Om * matSqrt Om) * δᵀ := by
            conv_lhs => rw [← matSqrt_mul_self Om hOm.posSemidef]
      _ = δ * ((matSqrt Om * matSqrt Om) * δᵀ) := by
            rw [Matrix.mul_assoc]
      _ = δ * (matSqrt Om * (matSqrt Om * δᵀ)) := by
            rw [Matrix.mul_assoc]
      _ = (δ * matSqrt Om) * (matSqrt Om * δᵀ) := by
            rw [Matrix.mul_assoc]
      _ = (δ * matSqrt Om) * ((matSqrt Om)ᵀ * δᵀ) := by
            rw [matSqrt_transpose]
      _ = (δ * matSqrt Om) * (δ * matSqrt Om)ᵀ := by
            rw [Matrix.transpose_mul]
  rw [hEq]
  have h := Matrix.posSemidef_self_mul_conjTranspose (A := δ * matSqrt Om)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma Kedge_rank (δ : Matrix (Fin m) (Fin n) ℝ)
    {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) :
    (Kedge δ Om).rank = δ.rank := by
  have hEq : Kedge δ Om = (δ * matSqrt Om) * (δ * matSqrt Om)ᵀ := by
    unfold Kedge
    calc δ * Om * δᵀ
        = δ * (matSqrt Om * matSqrt Om) * δᵀ := by
            conv_lhs => rw [← matSqrt_mul_self Om hOm.posSemidef]
      _ = δ * ((matSqrt Om * matSqrt Om) * δᵀ) := by rw [Matrix.mul_assoc]
      _ = δ * (matSqrt Om * (matSqrt Om * δᵀ)) := by rw [Matrix.mul_assoc]
      _ = (δ * matSqrt Om) * (matSqrt Om * δᵀ) := by rw [Matrix.mul_assoc]
      _ = (δ * matSqrt Om) * ((matSqrt Om)ᵀ * δᵀ) := by rw [matSqrt_transpose]
      _ = (δ * matSqrt Om) * (δ * matSqrt Om)ᵀ := by rw [Matrix.transpose_mul]
  have hunit_sqrt : IsUnit (matSqrt Om).det := by
    have hmul : matSqrt Om * matInvSqrt Om = 1 := matSqrt_mul_matInvSqrt Om hOm
    have hdet1 : (matSqrt Om).det * (matInvSqrt Om).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    have hne : (matSqrt Om).det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    exact isUnit_iff_ne_zero.mpr hne
  rw [hEq]
  calc ((δ * matSqrt Om) * (δ * matSqrt Om)ᵀ).rank
      = (δ * matSqrt Om).rank := Matrix.rank_self_mul_transpose _
    _ = δ.rank := Matrix.rank_mul_eq_left_of_isUnit_det (matSqrt Om) δ hunit_sqrt

lemma range_Kedge_eq_range_δ (δ : Matrix (Fin m) (Fin n) ℝ)
    {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) :
    (Kedge δ Om).mulVecLin.range = δ.mulVecLin.range := by
  have hle : (Kedge δ Om).mulVecLin.range ≤ δ.mulVecLin.range := by
    intro y hy
    rw [LinearMap.mem_range] at hy ⊢
    obtain ⟨x, rfl⟩ := hy
    refine ⟨Om *ᵥ (δᵀ *ᵥ x), ?_⟩
    change δ *ᵥ (Om *ᵥ (δᵀ *ᵥ x)) = Kedge δ Om *ᵥ x
    unfold Kedge
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Kedge_rank δ hOm]

lemma Kedge_mulVec_psInv_of_mem_range (δ : Matrix (Fin m) (Fin n) ℝ)
    {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) {r : Fin m → ℝ}
    (hr : r ∈ (Kedge δ Om).mulVecLin.range) :
    Kedge δ Om *ᵥ (psInv (Kedge δ Om) *ᵥ r) = r := by
  rw [LinearMap.mem_range] at hr
  obtain ⟨y, rfl⟩ := hr
  change Kedge δ Om *ᵥ (psInv (Kedge δ Om) *ᵥ (Kedge δ Om *ᵥ y)) =
    Kedge δ Om *ᵥ y
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    psInv_mul_self_mul (Kedge δ Om) (Kedge_posSemidef δ hOm)]

lemma rvec_mem_Kedge_range (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    rvec δ c xhat ∈ (Kedge δ Om).mulVecLin.range := by
  rw [range_Kedge_eq_range_δ δ hOm, LinearMap.mem_range]
  rw [LinearMap.mem_range] at hc
  obtain ⟨y, hxy⟩ := hc
  change δ *ᵥ y = c at hxy
  refine ⟨xhat - y, ?_⟩
  change δ *ᵥ (xhat - y) = rvec δ c xhat
  unfold rvec
  rw [Matrix.mulVec_sub, hxy]

lemma Kedge_mulVec_lamEdge (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    Kedge δ Om *ᵥ lamEdge δ c xhat Om = rvec δ c xhat :=
  Kedge_mulVec_psInv_of_mem_range δ hOm (rvec_mem_Kedge_range δ c xhat hOm hc)

lemma delta_mulVec_xConstrained (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    δ *ᵥ xConstrained δ c xhat Om = c := by
  unfold xConstrained
  rw [Matrix.mulVec_sub]
  have hK : δ *ᵥ (Om *ᵥ (δᵀ *ᵥ lamEdge δ c xhat Om)) =
      Kedge δ Om *ᵥ lamEdge δ c xhat Om := by
    unfold Kedge
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hK, Kedge_mulVec_lamEdge δ c xhat hOm hc]
  unfold rvec
  abel

lemma Om_inv_mulVec_xConstrained_sub (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) :
    Om⁻¹ *ᵥ (xConstrained δ c xhat Om - xhat) =
      -(δᵀ *ᵥ lamEdge δ c xhat Om) := by
  unfold xConstrained
  rw [show xhat - Om *ᵥ (δᵀ *ᵥ lamEdge δ c xhat Om) - xhat =
      -(Om *ᵥ (δᵀ *ᵥ lamEdge δ c xhat Om)) by abel]
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  have hOmInv : Om⁻¹ * Om = 1 :=
    Matrix.nonsing_inv_mul Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm.isUnit)
  rw [hOmInv, Matrix.one_mulVec]

lemma dotProduct_Om_inv_eq_matInvSqrt (Om : Matrix (Fin n) (Fin n) ℝ)
    (hOm : Om.PosDef) (h : Fin n → ℝ) :
    h ⬝ᵥ (Om⁻¹ *ᵥ h) =
      (matInvSqrt Om *ᵥ h) ⬝ᵥ (matInvSqrt Om *ᵥ h) := by
  have hA : matInvSqrt Om * matInvSqrt Om = Om⁻¹ :=
    matInvSqrt_mul_self Om hOm
  have hcalc := Matrix.dotProduct_transpose_mulVec (matInvSqrt Om) h
    (matInvSqrt Om *ᵥ h)
  rw [matInvSqrt_transpose Om] at hcalc
  rw [← hA, ← Matrix.mulVec_mulVec]
  exact hcalc

lemma Jconst_xConstrained_eq_lam (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef) :
    Jconst xhat Om (xConstrained δ c xhat Om) =
      lamEdge δ c xhat Om ⬝ᵥ (Kedge δ Om *ᵥ lamEdge δ c xhat Om) := by
  let lam := lamEdge δ c xhat Om
  set v : Fin n → ℝ := δᵀ *ᵥ lam with hv_def
  have hg : xConstrained δ c xhat Om - xhat = -(Om *ᵥ v) := by
    unfold xConstrained; rw [hv_def]; abel
  have hOmInv : Om⁻¹ * Om = 1 :=
    Matrix.nonsing_inv_mul Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm.isUnit)
  unfold Jconst
  rw [hg, Matrix.mulVec_neg, neg_dotProduct_neg]
  have hOmInvVec : ∀ w : Fin n → ℝ, Om⁻¹ *ᵥ (Om *ᵥ w) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, hOmInv, Matrix.one_mulVec]
  have hv : (Om *ᵥ v) ⬝ᵥ (Om⁻¹ *ᵥ (Om *ᵥ v)) = (Om *ᵥ v) ⬝ᵥ v := by
    rw [hOmInvVec v]
  rw [hv]
  have h2 : v ⬝ᵥ (Om *ᵥ v) = lam ⬝ᵥ (Kedge δ Om *ᵥ lam) := by
    rw [hv_def]
    calc (δᵀ *ᵥ lam) ⬝ᵥ (Om *ᵥ (δᵀ *ᵥ lam))
        = (Om *ᵥ (δᵀ *ᵥ lam)) ⬝ᵥ (δᵀ *ᵥ lam) := dotProduct_comm _ _
      _ = lam ⬝ᵥ (δ *ᵥ (Om *ᵥ (δᵀ *ᵥ lam))) :=
            Matrix.dotProduct_transpose_mulVec δ (Om *ᵥ (δᵀ *ᵥ lam)) lam
      _ = lam ⬝ᵥ (Kedge δ Om *ᵥ lam) := by
            congr 1
            unfold Kedge
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [dotProduct_comm, h2]

lemma Jconst_xConstrained_eq_r_psInv (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    Jconst xhat Om (xConstrained δ c xhat Om) =
      rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) := by
  rw [Jconst_xConstrained_eq_lam δ c xhat hOm]
  have hK := Kedge_mulVec_lamEdge δ c xhat hOm hc
  rw [hK]
  have hT := psInv_transpose (Kedge δ Om)
  calc lamEdge δ c xhat Om ⬝ᵥ rvec δ c xhat
      = rvec δ c xhat ⬝ᵥ lamEdge δ c xhat Om := dotProduct_comm _ _
    _ = rvec δ c xhat ⬝ᵥ ((psInv (Kedge δ Om))ᵀ *ᵥ rvec δ c xhat) := by
          rw [hT]; rfl
    _ = rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) := by rw [hT]

lemma Jconst_decomposition (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (x : Fin n → ℝ) :
    Jconst xhat Om x =
      Jconst xhat Om (xConstrained δ c xhat Om) +
        (x - xConstrained δ c xhat Om) ⬝ᵥ
          (Om⁻¹ *ᵥ (x - xConstrained δ c xhat Om)) -
        2 * ((δ *ᵥ x - c) ⬝ᵥ lamEdge δ c xhat Om) +
        2 * ((δ *ᵥ xConstrained δ c xhat Om - c) ⬝ᵥ lamEdge δ c xhat Om) := by
  let h := x - xConstrained δ c xhat Om
  let g := xConstrained δ c xhat Om - xhat
  have hx : x - xhat = h + g := by unfold h g; abel
  have hg : Om⁻¹ *ᵥ g = -(δᵀ *ᵥ lamEdge δ c xhat Om) :=
    Om_inv_mulVec_xConstrained_sub δ c xhat hOm
  have h1 : h ⬝ᵥ (δᵀ *ᵥ lamEdge δ c xhat Om) =
      (δ *ᵥ h) ⬝ᵥ lamEdge δ c xhat Om := by
    have hd := Matrix.dotProduct_transpose_mulVec (A := δ) (x := h)
      (y := lamEdge δ c xhat Om)
    rw [hd, dotProduct_comm]
  have hcross : h ⬝ᵥ (Om⁻¹ *ᵥ g) =
      -((δ *ᵥ x - c) ⬝ᵥ lamEdge δ c xhat Om) +
        ((δ *ᵥ xConstrained δ c xhat Om - c) ⬝ᵥ lamEdge δ c xhat Om) := by
    rw [hg, dotProduct_neg, h1]
    have hδh : δ *ᵥ h = δ *ᵥ x - δ *ᵥ xConstrained δ c xhat Om := by
      unfold h; rw [Matrix.mulVec_sub]
    rw [hδh]
    have hvec : δ *ᵥ x - δ *ᵥ xConstrained δ c xhat Om =
        (δ *ᵥ x - c) - (δ *ᵥ xConstrained δ c xhat Om - c) := by abel
    rw [hvec, sub_dotProduct, sub_dotProduct]
    ring
  have hOminvT : (Om⁻¹)ᵀ = Om⁻¹ := inv_transpose_of_posDef hOm
  have hcomm : g ⬝ᵥ (Om⁻¹ *ᵥ h) = h ⬝ᵥ (Om⁻¹ *ᵥ g) := by
    calc g ⬝ᵥ (Om⁻¹ *ᵥ h)
        = h ⬝ᵥ ((Om⁻¹)ᵀ *ᵥ g) :=
          (Matrix.dotProduct_transpose_mulVec (A := Om⁻¹) (x := h) (y := g)).symm
      _ = h ⬝ᵥ (Om⁻¹ *ᵥ g) := by rw [hOminvT]
  unfold Jconst
  change (x - xhat) ⬝ᵥ (Om⁻¹ *ᵥ (x - xhat)) =
    g ⬝ᵥ (Om⁻¹ *ᵥ g) +
      h ⬝ᵥ (Om⁻¹ *ᵥ h) -
      2 * ((δ *ᵥ x - c) ⬝ᵥ lamEdge δ c xhat Om) +
      2 * ((δ *ᵥ xConstrained δ c xhat Om - c) ⬝ᵥ lamEdge δ c xhat Om)
  rw [hx, Matrix.mulVec_add]
  calc (h + g) ⬝ᵥ (Om⁻¹ *ᵥ h + Om⁻¹ *ᵥ g)
      = (h + g) ⬝ᵥ (Om⁻¹ *ᵥ h) + (h + g) ⬝ᵥ (Om⁻¹ *ᵥ g) := by
          rw [dotProduct_add]
    _ = (h ⬝ᵥ (Om⁻¹ *ᵥ h) + g ⬝ᵥ (Om⁻¹ *ᵥ h)) +
        (h ⬝ᵥ (Om⁻¹ *ᵥ g) + g ⬝ᵥ (Om⁻¹ *ᵥ g)) := by
          rw [add_dotProduct, add_dotProduct]
    _ = g ⬝ᵥ (Om⁻¹ *ᵥ g) + h ⬝ᵥ (Om⁻¹ *ᵥ h) +
        2 * (h ⬝ᵥ (Om⁻¹ *ᵥ g)) := by rw [hcomm]; ring
    _ = g ⬝ᵥ (Om⁻¹ *ᵥ g) + h ⬝ᵥ (Om⁻¹ *ᵥ h) -
        2 * ((δ *ᵥ x - c) ⬝ᵥ lamEdge δ c xhat Om) +
        2 * ((δ *ᵥ xConstrained δ c xhat Om - c) ⬝ᵥ lamEdge δ c xhat Om) := by
          rw [hcross]; ring

lemma Jconst_ge_xConstrained (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) {x : Fin n → ℝ} (hx : δ *ᵥ x = c) :
    Jconst xhat Om (xConstrained δ c xhat Om) ≤ Jconst xhat Om x := by
  rw [Jconst_decomposition δ c xhat hOm x]
  have hxc : δ *ᵥ xConstrained δ c xhat Om = c :=
    delta_mulVec_xConstrained δ c xhat hOm hc
  rw [hx, hxc]
  simp only [sub_self, zero_dotProduct, sub_zero, mul_zero, zero_add, add_zero]
  exact le_add_of_nonneg_right (hOm.inv.posSemidef.dotProduct_mulVec_nonneg _)

lemma xConstrained_unique (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) {x : Fin n → ℝ} (hx : δ *ᵥ x = c)
    (hmin : Jconst xhat Om x = Jconst xhat Om (xConstrained δ c xhat Om)) :
    x = xConstrained δ c xhat Om := by
  rw [Jconst_decomposition δ c xhat hOm x] at hmin
  have hxc : δ *ᵥ xConstrained δ c xhat Om = c :=
    delta_mulVec_xConstrained δ c xhat hOm hc
  rw [hx, hxc] at hmin
  simp only [sub_self, zero_dotProduct, sub_zero, mul_zero, zero_add, add_zero] at hmin
  have hq : (x - xConstrained δ c xhat Om) ⬝ᵥ
      (Om⁻¹ *ᵥ (x - xConstrained δ c xhat Om)) = 0 := by linarith
  have hz : Om⁻¹ *ᵥ (x - xConstrained δ c xhat Om) = 0 := by
    have h := hOm.inv.posSemidef.dotProduct_mulVec_zero_iff
      (x := x - xConstrained δ c xhat Om)
    exact h.mp (by simpa using hq)
  have hz2 : x - xConstrained δ c xhat Om = 0 := by
    have hOmInv : Om * Om⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm.isUnit)
    have h := congrArg (fun v => Om *ᵥ v) hz
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hOmInv, Matrix.one_mulVec] at h
    exact h
  exact sub_eq_zero.mp hz2



lemma J_epsilon_eq (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig0 : Matrix (Fin m) (Fin m) ℝ} (hSig0 : Sig0.PosDef)
    (Om : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : Fin n → ℝ) :
    J δ c xhat (ε • Sig0) Om x =
      ε⁻¹ * Qzero δ c Sig0 x + Jconst xhat Om x := by
  unfold J Qzero Jconst
  rw [inv_smul_of_posDef hSig0 hε, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma dot_sq_le_Sig0 (w lam : Fin m → ℝ) {Sig0 : Matrix (Fin m) (Fin m) ℝ}
    (hSig0 : Sig0.PosDef) :
    (w ⬝ᵥ lam) ^ 2 ≤
      (w ⬝ᵥ (Sig0⁻¹ *ᵥ w)) * (lam ⬝ᵥ (Sig0 *ᵥ lam)) := by
  have hSigInv : Sig0⁻¹ * Sig0 = 1 :=
    Matrix.nonsing_inv_mul Sig0 ((Matrix.isUnit_iff_isUnit_det Sig0).mp hSig0.isUnit)
  have hSigInvVec : ∀ v : Fin m → ℝ, Sig0⁻¹ *ᵥ (Sig0 *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, hSigInv, Matrix.one_mulVec]
  have hcs := hSig0.inv.star_dotProduct_mulVec_mul_le w (Sig0 *ᵥ lam)
  have hxay : w ⬝ᵥ (Sig0⁻¹ *ᵥ (Sig0 *ᵥ lam)) = w ⬝ᵥ lam := by
    rw [hSigInvVec lam]
  have hyay : (Sig0 *ᵥ lam) ⬝ᵥ (Sig0⁻¹ *ᵥ (Sig0 *ᵥ lam)) =
      lam ⬝ᵥ (Sig0 *ᵥ lam) := by
    rw [hSigInvVec lam, dotProduct_comm]
  simp only [star_trivial] at hcs
  rw [hxay, hyay] at hcs
  simpa [sq] using hcs

lemma dot_le_sqrt_Sig0 (w lam : Fin m → ℝ) {Sig0 : Matrix (Fin m) (Fin m) ℝ}
    (hSig0 : Sig0.PosDef) :
    w ⬝ᵥ lam ≤ Real.sqrt
      ((w ⬝ᵥ (Sig0⁻¹ *ᵥ w)) * (lam ⬝ᵥ (Sig0 *ᵥ lam))) :=
  Real.le_sqrt_of_sq_le (dot_sq_le_Sig0 w lam hSig0)

lemma tendsto_zero_of_sq_le {ι : Type*} {l : Filter ι} {f B : ι → ℝ}
    (hB : Tendsto B l (𝓝 0)) (hBnn : ∀ᶠ i in l, 0 ≤ B i)
    (h : ∀ᶠ i in l, (f i) ^ 2 ≤ B i) :
    Tendsto f l (𝓝 0) := by
  have hsqrt : Tendsto (fun i => Real.sqrt (B i)) l (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => Real.sqrt x) 0 := Real.continuous_sqrt.continuousAt
    have h := hc.tendsto.comp hB
    simpa [Function.comp_def] using h
  have hsqt : Tendsto (fun i => (f i) ^ 2) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hB
    · filter_upwards with i; exact sq_nonneg (f i)
    · exact h
  have habs : Tendsto (fun i => |f i|) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg (f i)) ?_ hsqrt
    filter_upwards [hBnn, h] with i hBi hfi
    calc |f i| = Real.sqrt ((f i) ^ 2) := (Real.sqrt_sq_eq_abs (f i)).symm
      _ ≤ Real.sqrt (B i) := Real.sqrt_le_sqrt hfi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs

lemma tendsto_zero_of_coord_sq {ι : Type*} {l : Filter ι}
    (u : ι → Fin n → ℝ)
    (h : Tendsto (fun i => (u i) ⬝ᵥ (u i)) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro j
  refine tendsto_zero_of_sq_le h ?_ ?_
  · filter_upwards with i
    rw [dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (u i k)
  · filter_upwards with i
    have hterm : ∀ k, 0 ≤ (u i k) * (u i k) := fun k => mul_self_nonneg _
    have hle := Finset.single_le_sum (s := Finset.univ) (f := fun k => u i k * u i k)
      (fun k _ => hterm k) (Finset.mem_univ j)
    simpa [dotProduct, sq] using hle


lemma Jconst_decomposition_feasible (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) (x : Fin n → ℝ) :
    Jconst xhat Om x =
      Jconst xhat Om (xConstrained δ c xhat Om) +
        (x - xConstrained δ c xhat Om) ⬝ᵥ
          (Om⁻¹ *ᵥ (x - xConstrained δ c xhat Om)) -
        2 * ((δ *ᵥ x - c) ⬝ᵥ lamEdge δ c xhat Om) := by
  rw [Jconst_decomposition δ c xhat hOm x]
  have hxc : δ *ᵥ xConstrained δ c xhat Om = c :=
    delta_mulVec_xConstrained δ c xhat hOm hc
  rw [hxc, sub_self, zero_dotProduct, mul_zero, add_zero]

lemma xStar_tendsto_xConstrained_of_mem_range
    (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (xhat : Fin n → ℝ)
    {Sig0 : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig0 : Sig0.PosDef) (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    Tendsto (fun ε : ℝ => xStar δ c xhat (ε • Sig0) Om) (𝓝[>] (0 : ℝ))
      (𝓝 (xConstrained δ c xhat Om)) := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let xC : Fin n → ℝ := xConstrained δ c xhat Om
  let Mval : ℝ := Jconst xhat Om xC
  let lam : Fin m → ℝ := lamEdge δ c xhat Om
  let C : ℝ := lam ⬝ᵥ (Sig0 *ᵥ lam)
  have hCnonneg : 0 ≤ C := hSig0.posSemidef.dotProduct_mulVec_nonneg lam
  have hMval_nn : 0 ≤ Mval := hOm.inv.posSemidef.dotProduct_mulVec_nonneg (xC - xhat)
  have hεlim : Tendsto (fun ε : ℝ => ε) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let u : ℝ → Fin n → ℝ := fun ε =>
    matInvSqrt Om *ᵥ (xStar δ c xhat (ε • Sig0) Om - xC)
  -- Pointwise estimates for positive ε.
  have hest : ∀ᶠ ε : ℝ in l,
      (u ε) ⬝ᵥ (u ε) ≤
        2 * Real.sqrt ((ε * Mval) * C) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hεne : ε ≠ 0 := ne_of_gt hεpos
    have hSigEps : (ε • Sig0).PosDef := hSig0.smul hεpos
    let xEps : Fin n → ℝ := xStar δ c xhat (ε • Sig0) Om
    have hQxc : Qzero δ c Sig0 xC = 0 := by
      rw [Qzero_eq_zero_iff δ c hSig0 xC]
      exact delta_mulVec_xConstrained δ c xhat hOm hc
    have hJxC : J δ c xhat (ε • Sig0) Om xC = Mval := by
      rw [J_epsilon_eq δ c xhat hSig0 Om hεne xC, hQxc, mul_zero, zero_add]
    have hTHle : J δ c xhat (ε • Sig0) Om xEps ≤ Mval := by
      have hmin := J_ge_xStar δ c xhat (ε • Sig0) Om hSigEps hOm xC
      rwa [hJxC] at hmin
    have hJsplit : J δ c xhat (ε • Sig0) Om xEps =
        ε⁻¹ * Qzero δ c Sig0 xEps + Jconst xhat Om xEps :=
      J_epsilon_eq δ c xhat hSig0 Om hεne xEps
    have hQnn : 0 ≤ Qzero δ c Sig0 xEps := Qzero_nonneg δ c hSig0 xEps
    have hJnn : 0 ≤ Jconst xhat Om xEps :=
      hOm.inv.posSemidef.dotProduct_mulVec_nonneg (xEps - xhat)
    have hQbound : Qzero δ c Sig0 xEps ≤ ε * Mval := by
      have hmul := mul_le_mul_of_nonneg_left hTHle hεpos.le
      have hrewrite : ε * J δ c xhat (ε • Sig0) Om xEps =
          Qzero δ c Sig0 xEps + ε * Jconst xhat Om xEps := by
        rw [hJsplit, mul_add, ← mul_assoc, mul_inv_cancel₀ hεne, one_mul]
      have hεJnn : 0 ≤ ε * Jconst xhat Om xEps := mul_nonneg hεpos.le hJnn
      linarith
    have hJconst_le_m : Jconst xhat Om xEps ≤ Mval := by
      have hterm : 0 ≤ ε⁻¹ * Qzero δ c Sig0 xEps :=
        mul_nonneg (inv_nonneg.mpr hεpos.le) hQnn
      rw [hJsplit] at hTHle
      linarith
    have hdec := Jconst_decomposition_feasible δ c xhat hOm hc xEps
    have hdec' : Jconst xhat Om xEps =
        Mval + (xEps - xC) ⬝ᵥ (Om⁻¹ *ᵥ (xEps - xC)) -
          2 * ((δ *ᵥ xEps - c) ⬝ᵥ lam) := by
      simpa only [xC, lam, Mval] using hdec
    have h_energy : (xEps - xC) ⬝ᵥ (Om⁻¹ *ᵥ (xEps - xC)) ≤
        2 * ((δ *ᵥ xEps - c) ⬝ᵥ lam) := by
      linarith
    have hu_eq : (u ε) ⬝ᵥ (u ε) =
        (xEps - xC) ⬝ᵥ (Om⁻¹ *ᵥ (xEps - xC)) := by
      change (matInvSqrt Om *ᵥ (xEps - xC)) ⬝ᵥ
        (matInvSqrt Om *ᵥ (xEps - xC)) = _
      exact (dotProduct_Om_inv_eq_matInvSqrt Om hOm (xEps - xC)).symm
    have hcross_bound : (δ *ᵥ xEps - c) ⬝ᵥ lam ≤
        Real.sqrt ((Qzero δ c Sig0 xEps) * C) := by
      have h := dot_le_sqrt_Sig0 (δ *ᵥ xEps - c) lam hSig0
      simpa [Qzero, C] using h
    have hprod_le : Qzero δ c Sig0 xEps * C ≤ (ε * Mval) * C :=
      mul_le_mul_of_nonneg_right hQbound hCnonneg
    have hsqrt_le : Real.sqrt (Qzero δ c Sig0 xEps * C) ≤
        Real.sqrt ((ε * Mval) * C) := Real.sqrt_le_sqrt hprod_le
    rw [hu_eq]
    linarith
  -- Show the bounding sequence tends to zero.
  have hprodlim : Tendsto (fun ε : ℝ => (ε * Mval) * C) l (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ε * Mval) l (𝓝 (0 * Mval)) :=
      hεlim.mul tendsto_const_nhds
    have h2 : Tendsto (fun ε : ℝ => (ε * Mval) * C) l (𝓝 ((0 * Mval) * C)) :=
      h1.mul tendsto_const_nhds
    simpa using h2
  have hBlim : Tendsto (fun ε : ℝ => 2 * Real.sqrt ((ε * Mval) * C)) l (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => Real.sqrt x) 0 := Real.continuous_sqrt.continuousAt
    have hsq := hc.tendsto.comp hprodlim
    have h:= hsq.const_mul 2
    simpa using h
  have hulim_sq : Tendsto (fun ε : ℝ => (u ε) ⬝ᵥ (u ε)) l (𝓝 0) := by
    refine squeeze_zero' ?_ hest hBlim
    filter_upwards with ε
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u ε i)
  have hulim : Tendsto u l (𝓝 0) :=
    tendsto_zero_of_coord_sq u hulim_sq
  -- Recover `xEps - xC` from `u`.
  have hlim_h : Tendsto (fun ε : ℝ =>
      xStar δ c xhat (ε • Sig0) Om - xC) l (𝓝 0) := by
    have hmat : Continuous (fun v : Fin n → ℝ => matSqrt Om *ᵥ v) :=
      continuous_const.matrix_mulVec continuous_id
    have hcomp := (hmat.tendsto (0 : Fin n → ℝ)).comp hulim
    have hpoint : ∀ ε : ℝ,
        matSqrt Om *ᵥ (matInvSqrt Om *ᵥ
          (xStar δ c xhat (ε • Sig0) Om - xC)) =
          xStar δ c xhat (ε • Sig0) Om - xC := by
      intro ε
      rw [Matrix.mulVec_mulVec, matSqrt_mul_matInvSqrt Om hOm, Matrix.one_mulVec]
    have hcomp0 : Tendsto (fun ε : ℝ => matSqrt Om *ᵥ u ε) l (𝓝 0) := by
      simpa [Function.comp_def, Matrix.mulVec_zero] using hcomp
    have hfun : (fun ε : ℝ => matSqrt Om *ᵥ u ε) =
        (fun ε : ℝ => xStar δ c xhat (ε • Sig0) Om - xC) := by
      funext ε
      exact hpoint ε
    rw [hfun] at hcomp0
    exact hcomp0
  have hsum : Tendsto (fun ε : ℝ => xC +
      (xStar δ c xhat (ε • Sig0) Om - xC)) l (𝓝 (xC + 0)) :=
    tendsto_const_nhds.add hlim_h
  have hfun2 : (fun ε : ℝ => xC +
      (xStar δ c xhat (ε • Sig0) Om - xC)) =
      (fun ε : ℝ => xStar δ c xhat (ε • Sig0) Om) := by
    funext ε; abel
  rw [hfun2] at hsum
  simpa only [l, xC, add_zero] using hsum


lemma TH1_tendsto_of_mem_range (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig0 : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig0 : Sig0.PosDef) (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    Tendsto (fun ε : ℝ => TH1 δ c xhat (ε • Sig0) Om) (𝓝[>] (0 : ℝ))
      (𝓝 (rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat))) := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let xC : Fin n → ℝ := xConstrained δ c xhat Om
  let Mval : ℝ := Jconst xhat Om xC
  have hM_eq : Mval = rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) :=
    Jconst_xConstrained_eq_r_psInv δ c xhat hOm hc
  have hcontJ : Continuous (fun x : Fin n → ℝ => Jconst xhat Om x) := by
    unfold Jconst
    have hsub : Continuous (fun x : Fin n → ℝ => x - xhat) :=
      continuous_id.sub continuous_const
    have hmul : Continuous (fun x : Fin n → ℝ => Om⁻¹ *ᵥ (x - xhat)) :=
      continuous_const.matrix_mulVec hsub
    simpa [Function.comp_def] using hsub.dotProduct hmul
  have hxlim := xStar_tendsto_xConstrained_of_mem_range
    δ c xhat hSig0 hOm hc
  have hJlim : Tendsto (fun ε : ℝ =>
      Jconst xhat Om (xStar δ c xhat (ε • Sig0) Om)) l (𝓝 Mval) := by
    have hcomp := (hcontJ.tendsto xC).comp hxlim
    simpa [Function.comp_def, l, xC, Mval] using hcomp
  have hge : ∀ᶠ ε : ℝ in l,
      Jconst xhat Om (xStar δ c xhat (ε • Sig0) Om) ≤
        TH1 δ c xhat (ε • Sig0) Om := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hεne : ε ≠ 0 := ne_of_gt hεpos
    unfold TH1
    rw [J_epsilon_eq δ c xhat hSig0 Om hεne]
    have hnn : 0 ≤ ε⁻¹ * Qzero δ c Sig0 (xStar δ c xhat (ε • Sig0) Om) :=
      mul_nonneg (inv_nonneg.mpr hεpos.le)
        (Qzero_nonneg δ c hSig0 (xStar δ c xhat (ε • Sig0) Om))
    linarith
  have hle : ∀ᶠ ε : ℝ in l, TH1 δ c xhat (ε • Sig0) Om ≤ Mval := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hεne : ε ≠ 0 := ne_of_gt hεpos
    have hSigEps : (ε • Sig0).PosDef := hSig0.smul hεpos
    have hQxc : Qzero δ c Sig0 xC = 0 := by
      rw [Qzero_eq_zero_iff δ c hSig0 xC]
      exact delta_mulVec_xConstrained δ c xhat hOm hc
    have hJxC : J δ c xhat (ε • Sig0) Om xC = Mval := by
      rw [J_epsilon_eq δ c xhat hSig0 Om hεne xC, hQxc, mul_zero, zero_add]
    have hmin := J_ge_xStar δ c xhat (ε • Sig0) Om hSigEps hOm xC
    rw [hJxC] at hmin
    exact hmin
  have hlim : Tendsto (fun ε : ℝ => TH1 δ c xhat (ε • Sig0) Om) l (𝓝 Mval) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hJlim tendsto_const_nhds hge hle
  simpa [l, Mval, hM_eq] using hlim

lemma TH1_tendsto_atTop_of_not_mem_range
    (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (xhat : Fin n → ℝ)
    {Sig0 : Matrix (Fin m) (Fin m) ℝ} {Om : Matrix (Fin n) (Fin n) ℝ}
    (hSig0 : Sig0.PosDef) (hOm : Om.PosDef)
    (hc : c ∉ δ.mulVecLin.range) :
    Tendsto (fun ε : ℝ => TH1 δ c xhat (ε • Sig0) Om) (𝓝[>] (0 : ℝ)) atTop := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let Δ : ℝ := Erel δ c Sig0
  have hΔ : 0 < Δ := Erel_pos_of_not_mem_range δ c hSig0 hc
  have hbound : ∀ᶠ ε : ℝ in l, Δ * ε⁻¹ ≤ TH1 δ c xhat (ε • Sig0) Om := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hεne : ε ≠ 0 := ne_of_gt hεpos
    unfold TH1
    rw [J_epsilon_eq δ c xhat hSig0 Om hεne]
    have hE := Erel_le δ c hSig0 (xStar δ c xhat (ε • Sig0) Om)
    have hJnn : 0 ≤ Jconst xhat Om (xStar δ c xhat (ε • Sig0) Om) :=
      hOm.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hmul : ε⁻¹ * Δ ≤ ε⁻¹ * Qzero δ c Sig0 (xStar δ c xhat (ε • Sig0) Om) :=
      mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hεpos.le)
    have hcomm : Δ * ε⁻¹ = ε⁻¹ * Δ := mul_comm _ _
    linarith
  have hlim : Tendsto (fun ε : ℝ => Δ * ε⁻¹) l atTop := by
    have h0 : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero
    have h := h0.atTop_mul_pos hΔ (tendsto_const_nhds (x := Δ))
    simpa [l, mul_comm] using h
  exact tendsto_atTop_mono' l hbound hlim

lemma psInv_dot_nonneg_of_mem_range (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ}
    (hOm : Om.PosDef) (hc : c ∈ δ.mulVecLin.range) :
    0 ≤ rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) := by
  rw [← Jconst_xConstrained_eq_r_psInv δ c xhat hOm hc]
  unfold Jconst
  exact hOm.inv.posSemidef.dotProduct_mulVec_nonneg _

lemma psInv_dot_eq_zero_iff_of_mem_range (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ}
    (hOm : Om.PosDef) (hc : c ∈ δ.mulVecLin.range) :
    rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) = 0 ↔
      rvec δ c xhat = 0 := by
  constructor
  · intro h0
    have hval := Jconst_xConstrained_eq_r_psInv δ c xhat hOm hc
    have hJ0 : Jconst xhat Om (xConstrained δ c xhat Om) = 0 := by
      rw [hval, h0]
    have hz : Om⁻¹ *ᵥ (xConstrained δ c xhat Om - xhat) = 0 := by
      have h := hOm.inv.posSemidef.dotProduct_mulVec_zero_iff
        (x := xConstrained δ c xhat Om - xhat)
      exact h.mp (by simpa [Jconst] using hJ0)
    have hdiff : xConstrained δ c xhat Om - xhat = 0 := by
      have hOmInv : Om * Om⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm.isUnit)
      have h := congrArg (fun v => Om *ᵥ v) hz
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hOmInv, Matrix.one_mulVec] at h
      exact h
    have hxC : xConstrained δ c xhat Om = xhat := sub_eq_zero.mp hdiff
    unfold rvec
    rw [← delta_mulVec_xConstrained δ c xhat hOm hc, hxC, sub_self]
  · intro hzero
    rw [hzero]
    simp

lemma finrank_ker_transpose_eq (δ : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker (δᵀ).mulVecLin) = m - δ.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (δᵀ).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose,
    Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_fin] at h
  omega

lemma finrank_quotient_range_eq (δ : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ ((Fin m → ℝ) ⧸ δ.mulVecLin.range) = m - δ.rank := by
  rw [Submodule.finrank_quotient, Matrix.finrank_range_mulVecLin,
    Module.finrank_fintype_fun_eq_card]
  simp

end

end LeanProofs.Lemma1
