import LeanProofs.Lemma1.Part1

/-! # Lemma 1, Part 2: relative-sheaf limit -/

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
set_option maxHeartbeats 1000000

open Matrix Filter Topology
open scoped Matrix Topology
open LeanProofs.Theorem1

namespace LeanProofs.Lemma1

noncomputable section

variable {m n : ℕ}

/-- Unconstrained (pure relative-sheaf) objective. -/
def Qzero (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) : ℝ :=
  (δ *ᵥ x - c) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x - c))

/-- Unconstrained normal matrix `δᵀ Σ⁻¹ δ`. -/
def Lzero (δ : Matrix (Fin m) (Fin n) ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  δᵀ * Sig⁻¹ * δ

/-- Unconstrained least-squares minimizer. -/
def xRel (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) : Fin n → ℝ :=
  psInv (Lzero δ Sig) *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c))

/-- Constrained residual value `E_rel`. -/
def Erel (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Qzero δ c Sig (xRel δ c Sig)

lemma dotProduct_Lzero (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Lzero δ Sig *ᵥ x) =
      (δ *ᵥ x) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) := by
  unfold Lzero
  have hvec : (δᵀ * Sig⁻¹ * δ) *ᵥ x = δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc x ⬝ᵥ ((δᵀ * Sig⁻¹ * δ) *ᵥ x)
      = x ⬝ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x))) := by rw [hvec]
    _ = (Sig⁻¹ *ᵥ (δ *ᵥ x)) ⬝ᵥ (δ *ᵥ x) := by
          rw [Matrix.dotProduct_transpose_mulVec]
    _ = (δ *ᵥ x) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) := dotProduct_comm _ _

lemma Lzero_posSemidef (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (hSig : Sig.PosDef) :
    (Lzero δ Sig).PosSemidef := by
  unfold Lzero
  have h := hSig.inv.posSemidef.conjTranspose_mul_mul_same (B := δ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

lemma Lzero_mulVec_eq (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    Lzero δ Sig *ᵥ x = δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) := by
  unfold Lzero
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma Lzero_mulVec_eq_zero_iff (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) (x : Fin n → ℝ) :
    Lzero δ Sig *ᵥ x = 0 ↔ δ *ᵥ x = 0 := by
  constructor
  · intro hL
    by_contra hx
    have hpos : 0 < (δ *ᵥ x) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) :=
      hSig.inv.dotProduct_mulVec_pos hx
    have hzero : x ⬝ᵥ (Lzero δ Sig *ᵥ x) = 0 := by
      rw [hL, dotProduct_zero]
    rw [dotProduct_Lzero] at hzero
    linarith
  · intro hx
    rw [Lzero_mulVec_eq, hx]
    simp

lemma Lzero_ker_eq (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    (Lzero δ Sig).mulVecLin.ker = δ.mulVecLin.ker := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  simp only [Matrix.mulVecLin_apply]
  exact Lzero_mulVec_eq_zero_iff δ hSig x

lemma Lzero_rank (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    (Lzero δ Sig).rank = δ.rank := by
  have hker := Lzero_ker_eq δ hSig
  have h1 := LinearMap.finrank_range_add_finrank_ker (Lzero δ Sig).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker δ.mulVecLin
  rw [hker] at h1
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h1
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h2
  simp at h1 h2
  omega

lemma Lzero_posDef_of_injective (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef)
    (hδ : Function.Injective δ.mulVec) :
    (Lzero δ Sig).PosDef := by
  have hpsd := Lzero_posSemidef δ Sig hSig
  rw [hpsd.posDef_iff_mulVec_injective]
  intro x y hxy
  have hzero : Lzero δ Sig *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hδz : δ *ᵥ (x - y) = 0 := (Lzero_mulVec_eq_zero_iff δ hSig (x - y)).mp hzero
  have h0 : δ *ᵥ (x - y) = δ *ᵥ 0 := by simpa using hδz
  exact sub_eq_zero.mp (hδ h0)

/-- Range of `δᵀ Σ⁻¹` equals range of `δᵀ Σ⁻¹ δ`. -/
lemma range_Lzero_eq_range_transpose (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    (Lzero δ Sig).mulVecLin.range = (δᵀ * Sig⁻¹).mulVecLin.range := by
  have hle : (Lzero δ Sig).mulVecLin.range ≤ (δᵀ * Sig⁻¹).mulVecLin.range := by
    intro y hy
    rw [LinearMap.mem_range] at hy ⊢
    obtain ⟨x, rfl⟩ := hy
    refine ⟨δ *ᵥ x, ?_⟩
    change (δᵀ * Sig⁻¹) *ᵥ (δ *ᵥ x) = (Lzero δ Sig) *ᵥ x
    rw [Lzero, Matrix.mulVec_mulVec]
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Lzero_rank δ hSig]
  have hunit : IsUnit (Sig⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det (Sig⁻¹)).mp hSig.inv.isUnit
  symm
  calc (δᵀ * Sig⁻¹).rank = (δᵀ).rank :=
        Matrix.rank_mul_eq_left_of_isUnit_det (Sig⁻¹) (δᵀ) hunit
    _ = δ.rank := Matrix.rank_transpose δ

lemma Lzero_mulVec_xRel (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    Lzero δ Sig *ᵥ xRel δ c Sig = δᵀ *ᵥ (Sig⁻¹ *ᵥ c) := by
  have hmem : δᵀ *ᵥ (Sig⁻¹ *ᵥ c) ∈ (Lzero δ Sig).mulVecLin.range := by
    rw [range_Lzero_eq_range_transpose δ hSig, LinearMap.mem_range]
    refine ⟨c, ?_⟩
    change (δᵀ * Sig⁻¹) *ᵥ c = δᵀ *ᵥ (Sig⁻¹ *ᵥ c)
    rw [← Matrix.mulVec_mulVec]
  rw [LinearMap.mem_range] at hmem
  obtain ⟨z, hz⟩ := hmem
  change Lzero δ Sig *ᵥ z = δᵀ *ᵥ (Sig⁻¹ *ᵥ c) at hz
  unfold xRel
  calc Lzero δ Sig *ᵥ (psInv (Lzero δ Sig) *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c)))
      = Lzero δ Sig *ᵥ (psInv (Lzero δ Sig) *ᵥ (Lzero δ Sig *ᵥ z)) := by
          rw [← hz]
    _ = (Lzero δ Sig * psInv (Lzero δ Sig)) *ᵥ (Lzero δ Sig *ᵥ z) := by
          rw [Matrix.mulVec_mulVec]
    _ = ((Lzero δ Sig * psInv (Lzero δ Sig)) * Lzero δ Sig) *ᵥ z := by
          rw [Matrix.mulVec_mulVec]
    _ = Lzero δ Sig *ᵥ z := by
          rw [psInv_mul_self_mul (Lzero δ Sig) (Lzero_posSemidef δ Sig hSig)]
    _ = δᵀ *ᵥ (Sig⁻¹ *ᵥ c) := hz

lemma inv_smul_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) {ω : ℝ} (hω : ω ≠ 0) :
    (ω • A)⁻¹ = ω⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hω, one_smul]
  exact Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

lemma dotProduct_Atilde_Stilde (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (Om : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (Atilde δ *ᵥ x) ⬝ᵥ (Stilde Sig Om *ᵥ (Atilde δ *ᵥ x)) =
      x ⬝ᵥ (Ltilde δ Sig Om *ᵥ x) := by
  have hL : Ltilde δ Sig Om *ᵥ x =
      (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ (Atilde δ *ᵥ x)) := by
    unfold Ltilde
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hL, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

lemma J_ge_xStar (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ)
    (hSig : Sig.PosDef) (hOm : Om.PosDef) (x : Fin n → ℝ) :
    J δ c xhat Sig Om (xStar δ c xhat Sig Om) ≤ J δ c xhat Sig Om x := by
  rw [J_decomposition δ c xhat Sig Om hSig hOm x]
  have hnn : 0 ≤ (Atilde δ *ᵥ (x - xStar δ c xhat Sig Om)) ⬝ᵥ
      (Stilde Sig Om *ᵥ (Atilde δ *ᵥ (x - xStar δ c xhat Sig Om))) := by
    rw [dotProduct_Atilde_Stilde]
    exact (Ltilde_posDef δ hSig hOm).posSemidef.dotProduct_mulVec_nonneg _
  linarith

lemma TH1_le_J (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ)
    (hSig : Sig.PosDef) (hOm : Om.PosDef) (x : Fin n → ℝ) :
    TH1 δ c xhat Sig Om ≤ J δ c xhat Sig Om x :=
  J_ge_xStar δ c xhat Sig Om hSig hOm x

lemma Erel_attained (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) :
    ∃ x : Fin n → ℝ, Erel δ c Sig = Qzero δ c Sig x :=
  ⟨xRel δ c Sig, rfl⟩

lemma Qzero_nonneg (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) (x : Fin n → ℝ) :
    0 ≤ Qzero δ c Sig x :=
  hSig.inv.posSemidef.dotProduct_mulVec_nonneg _

lemma Qzero_eq_zero_iff (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) (x : Fin n → ℝ) :
    Qzero δ c Sig x = 0 ↔ δ *ᵥ x = c := by
  constructor
  · intro hq
    by_contra hv
    have hpos : 0 < (δ *ᵥ x - c) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x - c)) :=
      hSig.inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hv)
    unfold Qzero at hq
    linarith
  · intro h
    unfold Qzero
    rw [h, sub_self, Matrix.mulVec_zero, dotProduct_zero]

lemma Qzero_decomposition (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) (x : Fin n → ℝ) :
    Qzero δ c Sig x =
      Erel δ c Sig +
        (δ *ᵥ (x - xRel δ c Sig)) ⬝ᵥ
          (Sig⁻¹ *ᵥ (δ *ᵥ (x - xRel δ c Sig))) := by
  let y : Fin m → ℝ := δ *ᵥ (x - xRel δ c Sig)
  let h : Fin m → ℝ := δ *ᵥ xRel δ c Sig - c
  have hnorm : δᵀ *ᵥ (Sig⁻¹ *ᵥ h) = 0 := by
    change δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ xRel δ c Sig - c)) = 0
    calc δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ xRel δ c Sig - c))
        = δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ xRel δ c Sig)) - δᵀ *ᵥ (Sig⁻¹ *ᵥ c) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      _ = Lzero δ Sig *ᵥ xRel δ c Sig - δᵀ *ᵥ (Sig⁻¹ *ᵥ c) := by
            rw [← Lzero_mulVec_eq δ Sig (xRel δ c Sig)]
      _ = 0 := by rw [Lzero_mulVec_xRel δ c hSig, sub_self]
  have hsum : δ *ᵥ x - c = y + h := by
    change δ *ᵥ x - c = δ *ᵥ (x - xRel δ c Sig) + (δ *ᵥ xRel δ c Sig - c)
    rw [Matrix.mulVec_sub]
    abel
  have hcross : y ⬝ᵥ (Sig⁻¹ *ᵥ h) = 0 := by
    have := congrArg (fun v => (x - xRel δ c Sig) ⬝ᵥ v) hnorm
    rw [Matrix.dotProduct_transpose_mulVec] at this
    have hcomm := dotProduct_comm y (Sig⁻¹ *ᵥ h)
    rw [hcomm]
    simpa only [dotProduct_zero] using this
  have hcross' : h ⬝ᵥ (Sig⁻¹ *ᵥ y) = 0 := by
    have hSym : (Sig⁻¹)ᵀ = Sig⁻¹ := inv_transpose_of_posDef hSig
    rw [← hSym, Matrix.dotProduct_transpose_mulVec]
    exact hcross
  unfold Qzero Erel
  rw [hsum]
  change (y + h) ⬝ᵥ (Sig⁻¹ *ᵥ (y + h)) =
    h ⬝ᵥ (Sig⁻¹ *ᵥ h) + y ⬝ᵥ (Sig⁻¹ *ᵥ y)
  rw [Matrix.mulVec_add]
  simp only [dotProduct_add, add_dotProduct]
  rw [hcross, hcross']
  ring

lemma Erel_le (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) (x : Fin n → ℝ) :
    Erel δ c Sig ≤ Qzero δ c Sig x := by
  rw [Qzero_decomposition δ c hSig x]
  have hnn : 0 ≤ (δ *ᵥ (x - xRel δ c Sig)) ⬝ᵥ
      (Sig⁻¹ *ᵥ (δ *ᵥ (x - xRel δ c Sig))) :=
    hSig.inv.posSemidef.dotProduct_mulVec_nonneg _
  linarith

lemma Erel_eq_zero_iff_mem_range (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) :
    Erel δ c Sig = 0 ↔ c ∈ δ.mulVecLin.range := by
  constructor
  · intro hE
    rw [LinearMap.mem_range]
    refine ⟨xRel δ c Sig, ?_⟩
    have h0 : Qzero δ c Sig (xRel δ c Sig) = 0 := hE
    exact (Qzero_eq_zero_iff δ c hSig (xRel δ c Sig)).mp h0
  · intro hmem
    rw [LinearMap.mem_range] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hQx : Qzero δ c Sig x = 0 :=
      (Qzero_eq_zero_iff δ c hSig x).mpr hx
    have hle := Erel_le δ c hSig x
    have hnn : 0 ≤ Erel δ c Sig := by
      unfold Erel
      exact Qzero_nonneg δ c hSig _
    linarith

lemma Erel_pos_of_not_mem_range (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef)
    (hc : c ∉ δ.mulVecLin.range) :
    0 < Erel δ c Sig := by
  have hnn : 0 ≤ Erel δ c Sig := by
    unfold Erel
    exact Qzero_nonneg δ c hSig _
  have hne : Erel δ c Sig ≠ 0 := by
    intro h0
    exact hc ((Erel_eq_zero_iff_mem_range δ c hSig).mp h0)
  exact lt_of_le_of_ne hnn (Ne.symm hne)

lemma J_omega_eq (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    {Om0 : Matrix (Fin n) (Fin n) ℝ} (hOm0 : Om0.PosDef)
    {ω : ℝ} (hω : ω ≠ 0) (x : Fin n → ℝ) :
    J δ c xhat Sig (ω • Om0) x =
      Qzero δ c Sig x +
        ω⁻¹ * ((x - xhat) ⬝ᵥ (Om0⁻¹ *ᵥ (x - xhat))) := by
  unfold J Qzero
  rw [inv_smul_of_posDef hOm0 hω, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma TH1_tendsto_Erel (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    {Om0 : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm0 : Om0.PosDef) :
    Tendsto (fun ω : ℝ => TH1 δ c xhat Sig (ω • Om0)) atTop
      (𝓝 (Erel δ c Sig)) := by
  let C : ℝ := (xRel δ c Sig - xhat) ⬝ᵥ (Om0⁻¹ *ᵥ (xRel δ c Sig - xhat))
  have hC : 0 ≤ C := hOm0.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hpos : ∀ᶠ ω : ℝ in atTop, 0 < ω := eventually_gt_atTop 0
  have hge : ∀ᶠ ω : ℝ in atTop,
      Erel δ c Sig ≤ TH1 δ c xhat Sig (ω • Om0) := by
    filter_upwards [hpos] with ω hω
    have hOmω : (ω • Om0).PosDef := hOm0.smul hω
    unfold TH1
    rw [J_omega_eq δ c xhat Sig hOm0 (ne_of_gt hω)]
    have hnn : 0 ≤ ω⁻¹ * ((xStar δ c xhat Sig (ω • Om0) - xhat) ⬝ᵥ
        (Om0⁻¹ *ᵥ (xStar δ c xhat Sig (ω • Om0) - xhat))) := by
      exact mul_nonneg (inv_nonneg.mpr hω.le)
        (hOm0.inv.posSemidef.dotProduct_mulVec_nonneg _)
    have hE := Erel_le δ c hSig (xStar δ c xhat Sig (ω • Om0))
    linarith
  have hle : ∀ᶠ ω : ℝ in atTop,
      TH1 δ c xhat Sig (ω • Om0) ≤ Erel δ c Sig + C * ω⁻¹ := by
    filter_upwards [hpos] with ω hω
    have hOmω : (ω • Om0).PosDef := hOm0.smul hω
    have hmin := J_ge_xStar δ c xhat Sig (ω • Om0) hSig hOmω (xRel δ c Sig)
    have hJ := J_omega_eq δ c xhat Sig hOm0 (ne_of_gt hω) (xRel δ c Sig)
    have hJ' : J δ c xhat Sig (ω • Om0) (xRel δ c Sig) =
        Erel δ c Sig + C * ω⁻¹ := by
      rw [hJ]
      change Qzero δ c Sig (xRel δ c Sig) +
        ω⁻¹ * ((xRel δ c Sig - xhat) ⬝ᵥ (Om0⁻¹ *ᵥ (xRel δ c Sig - xhat))) =
        Erel δ c Sig + C * ω⁻¹
      have hqx : Qzero δ c Sig (xRel δ c Sig) = Erel δ c Sig := rfl
      have hcomm : ω⁻¹ * C = C * ω⁻¹ := mul_comm _ _
      rw [hqx, hcomm]
    unfold TH1
    exact hmin.trans (le_of_eq hJ')
  have hlim : Tendsto (fun ω : ℝ => Erel δ c Sig + C * ω⁻¹) atTop
      (𝓝 (Erel δ c Sig)) := by
    have hinv : Tendsto (fun ω : ℝ => ω⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero
    have h := (tendsto_const_nhds (x := Erel δ c Sig)).add (hinv.const_mul C)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim hge hle


lemma continuousAt_matrix_inv_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) :
    ContinuousAt Inv.inv A := by
  have hdet : A.det ≠ 0 := ne_of_gt hA.det_pos
  have hcont : ContinuousAt Ring.inverse A.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact continuousAt_matrix_inv A hcont

lemma Ltilde_smul_Om (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) {Om0 : Matrix (Fin n) (Fin n) ℝ}
    (hOm0 : Om0.PosDef) {ω : ℝ} (hω : ω ≠ 0) :
    Ltilde δ Sig (ω • Om0) = Lzero δ Sig + ω⁻¹ • Om0⁻¹ := by
  rw [Ltilde_eq, Lzero, inv_smul_of_posDef hOm0 hω]

lemma xStar_eq_inv_formula (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    (Om : Matrix (Fin n) (Fin n) ℝ) :
    xStar δ c xhat Sig Om =
      (Ltilde δ Sig Om)⁻¹ *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c) + Om⁻¹ *ᵥ xhat) := by
  unfold xStar
  rw [Atilde_transpose_Stilde_ctilde]

lemma xStar_tendsto_Lzero_inv (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) (Sig : Matrix (Fin m) (Fin m) ℝ)
    {Om0 : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hOm0 : Om0.PosDef)
    (hδinj : Function.Injective δ.mulVec) :
    Tendsto (fun ω : ℝ => xStar δ c xhat Sig (ω • Om0)) atTop
      (𝓝 ((Lzero δ Sig)⁻¹ *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c)))) := by
  have hL0 : (Lzero δ Sig).PosDef := Lzero_posDef_of_injective δ hSig hδinj
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ω => Lzero δ Sig + ω⁻¹ • Om0⁻¹
  let r : ℝ → Fin n → ℝ := fun ω => δᵀ *ᵥ (Sig⁻¹ *ᵥ c) + ω⁻¹ • (Om0⁻¹ *ᵥ xhat)
  let r0 : Fin n → ℝ := δᵀ *ᵥ (Sig⁻¹ *ᵥ c)
  have hinv : Tendsto (fun ω : ℝ => ω⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hMlim : Tendsto M atTop (𝓝 (Lzero δ Sig)) := by
    have hmap : Continuous (fun t : ℝ => Lzero δ Sig + t • (Om0⁻¹)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h := (hmap.tendsto 0).comp hinv
    simpa only [M, Function.comp_def, zero_smul, add_zero] using h
  have hrlim : Tendsto r atTop (𝓝 r0) := by
    have hmap : Continuous (fun t : ℝ => r0 + t • (Om0⁻¹ *ᵥ xhat)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h := (hmap.tendsto 0).comp hinv
    simpa only [r, r0, Function.comp_def, zero_smul, add_zero] using h
  have hMinvlim : Tendsto (fun ω : ℝ => (M ω)⁻¹) atTop (𝓝 ((Lzero δ Sig)⁻¹)) :=
    (continuousAt_matrix_inv_of_posDef hL0).tendsto.comp hMlim
  have hprodlim : Tendsto (fun ω : ℝ => (M ω)⁻¹ *ᵥ r ω) atTop
      (𝓝 ((Lzero δ Sig)⁻¹ *ᵥ r0)) := by
    have hcont : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
        p.1 *ᵥ p.2) := continuous_fst.matrix_mulVec continuous_snd
    exact (hcont.tendsto ((Lzero δ Sig)⁻¹, r0)).comp (hMinvlim.prodMk_nhds hrlim)
  have hevent : ∀ᶠ ω : ℝ in atTop,
      xStar δ c xhat Sig (ω • Om0) = (M ω)⁻¹ *ᵥ r ω := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    have hωne : ω ≠ 0 := ne_of_gt hω
    have hOmω : (ω • Om0).PosDef := hOm0.smul hω
    have hMeq : M ω = Ltilde δ Sig (ω • Om0) := (Ltilde_smul_Om δ Sig hOm0 hωne).symm
    have hx : Ltilde δ Sig (ω • Om0) *ᵥ xStar δ c xhat Sig (ω • Om0) = r ω := by
      rw [Ltilde_mulVec_xStar δ c xhat hSig hOmω]
      unfold r
      rw [inv_smul_of_posDef hOm0 hωne, Matrix.smul_mulVec]
    have hMx : M ω *ᵥ xStar δ c xhat Sig (ω • Om0) = r ω := by
      rw [hMeq]; exact hx
    have hminv : (M ω)⁻¹ *ᵥ (M ω *ᵥ xStar δ c xhat Sig (ω • Om0)) =
        xStar δ c xhat Sig (ω • Om0) := by
      rw [Matrix.mulVec_mulVec]
      have hrinv : (M ω)⁻¹ * M ω = 1 := by
        rw [hMeq]
        exact Ltilde_inv_mul δ hSig hOmω
      rw [hrinv, Matrix.one_mulVec]
    rw [hMx] at hminv
    exact hminv.symm
  exact hprodlim.congr' (hevent.mono fun ω h => h.symm)

end

end LeanProofs.Lemma1
