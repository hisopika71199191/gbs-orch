import LeanProofs.Prop2.Part1

/-! # Proposition 2, Part 2: kernel structure, projected drift, and zero disagreement -/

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
set_option linter.longDeclaration false

open Matrix MeasureTheory ProbabilityTheory
open LeanProofs.Theorem1
open scoped Matrix BigOperators ENNReal

namespace LeanProofs.Prop2

/-! ## Kernel equivalence and edge annihilation -/

/-- Predicate: a square matrix has a nontrivial kernel. -/
def hasKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0

lemma Lmat_mul_matInvSqrt_eq {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    Lmat δ Sig * matInvSqrt D = matSqrt D * LbarMat δ Sig D := by
  unfold LbarMat
  symm
  calc matSqrt D * (matInvSqrt D * Lmat δ Sig * matInvSqrt D)
      = (matSqrt D * matInvSqrt D) * Lmat δ Sig * matInvSqrt D := by
          simp only [Matrix.mul_assoc]
    _ = 1 * Lmat δ Sig * matInvSqrt D := by rw [matSqrt_mul_matInvSqrt D hD]
    _ = Lmat δ Sig * matInvSqrt D := by simp

lemma Lmat_mulVec_matInvSqrt {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (v : Fin n → ℝ) :
    Lmat δ Sig *ᵥ (matInvSqrt D *ᵥ v) =
      matSqrt D *ᵥ (LbarMat δ Sig D *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Lmat_mul_matInvSqrt_eq δ hD]

lemma Lmat_mulVec_matSqrt {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (x : Fin n → ℝ) :
    Lmat δ Sig *ᵥ x = matSqrt D *ᵥ (LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ x)) := by
  rw [Lmat_eq_matSqrt_mul_Lbar_mul_matSqrt (Sig := Sig) δ hD]
  simp only [Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc]

lemma ker_Lmat_iff_ker_Lbar {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    hasKernel (Lmat δ Sig) ↔ hasKernel (LbarMat δ Sig D) := by
  constructor
  · rintro ⟨x, hxne, hx⟩
    refine ⟨matSqrt D *ᵥ x, ?_, ?_⟩
    · intro hv
      have h0 : matInvSqrt D *ᵥ (matSqrt D *ᵥ x) = 0 := by
        rw [hv, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, matInvSqrt_mul_matSqrt D hD, Matrix.one_mulVec] at h0
      exact hxne h0
    · have hL := Lmat_mulVec_matSqrt (Sig := Sig) δ hD x
      have htmp : matSqrt D *ᵥ (LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ x)) = 0 := by
        rw [← hL]; exact hx
      have h2 := congrArg (fun z => matInvSqrt D *ᵥ z) htmp
      simp only [Matrix.mulVec_zero] at h2
      rw [Matrix.mulVec_mulVec, matInvSqrt_mul_matSqrt D hD, Matrix.one_mulVec] at h2
      exact h2
  · rintro ⟨v, hvne, hv⟩
    refine ⟨matInvSqrt D *ᵥ v, ?_, ?_⟩
    · intro hx
      have h0 : matSqrt D *ᵥ (matInvSqrt D *ᵥ v) = 0 := by
        rw [hx, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, matSqrt_mul_matInvSqrt D hD, Matrix.one_mulVec] at h0
      exact hvne h0
    · have hL := Lmat_mulVec_matInvSqrt (Sig := Sig) δ hD v
      rw [hL, hv, Matrix.mulVec_zero]

lemma ker_Lbar_iff_lambda1_zero {m n : ℕ} [NeZero n]
    (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) :
    hasKernel (LbarMat δ Sig D) ↔ lambda1 (LbarMat δ Sig D) = 0 := by
  have hA : (LbarMat δ Sig D).IsHermitian := LbarMat_isHermitian δ hSig hD
  have hpsd : (LbarMat δ Sig D).PosSemidef := LbarMat_posSemidef δ hSig hD
  constructor
  · rintro ⟨v, hvne, hv⟩
    have hlow := rayleigh_lower hA v
    rw [hv, dotProduct_zero] at hlow
    have hupper : lambda1 (LbarMat δ Sig D) ≤ 0 := by
      have he2 : 0 < e2 v := e2_pos_of_ne_zero hvne
      by_contra hnot
      have hpos : 0 < lambda1 (LbarMat δ Sig D) := lt_of_not_ge hnot
      have hmul : 0 < lambda1 (LbarMat δ Sig D) * e2 v := mul_pos hpos he2
      linarith
    exact le_antisymm hupper (lambda1_nonneg_of_posSemidef hpsd)
  · intro hlam
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambda1 hA
    have hi0 : hA.eigenvalues i = 0 := by rw [hi, hlam]
    obtain ⟨v, hvne, hv2, hvA⟩ := exists_eigenvector_eq_of_eig hA i
    refine ⟨v, hvne, ?_⟩
    rw [hvA, hi0, zero_smul]

theorem kernel_equivalence {m n : ℕ} [NeZero n]
    (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) :
    (hasKernel (Lmat δ Sig) ↔ hasKernel (LbarMat δ Sig D)) ∧
      (hasKernel (LbarMat δ Sig D) ↔ lambda1 (LbarMat δ Sig D) = 0) :=
  ⟨ker_Lmat_iff_ker_Lbar δ hD, ker_Lbar_iff_lambda1_zero δ hSig hD⟩

lemma e2_smul_eq_one_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hvne : v ≠ 0) :
    e2 (((Real.sqrt (e2 v))⁻¹) • v) = 1 := by
  have hpos : 0 < e2 v := e2_pos_of_ne_zero hvne
  have hsq : Real.sqrt (e2 v) ^ 2 = e2 v := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (e2 v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  rw [e2_smul]
  field_simp [hne]
  rw [hsq]

lemma exists_unit_kernel_vector {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hker : hasKernel (LbarMat δ Sig D)) :
    ∃ v : Fin n → ℝ, e2 v = 1 ∧ LbarMat δ Sig D *ᵥ v = 0 := by
  obtain ⟨u, hune, hu⟩ := hker
  refine ⟨((Real.sqrt (e2 u))⁻¹) • u, e2_smul_eq_one_of_ne_zero hune, ?_⟩
  rw [Matrix.mulVec_smul, hu, smul_zero]

lemma ker_Lmat_iff_delta_zero {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} (hSig : Sig.PosDef) (z : Fin n → ℝ) :
    Lmat δ Sig *ᵥ z = 0 ↔ δ *ᵥ z = 0 := by
  constructor
  · intro hz
    have hq : z ⬝ᵥ (Lmat δ Sig *ᵥ z) = 0 := by rw [hz]; simp
    rw [Lmat_dotProduct_mulVec] at hq
    have hwz : δ *ᵥ z = 0 := by
      by_contra hw
      have hpos : 0 < (δ *ᵥ z) ⬝ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ z)) :=
        hSig.inv.dotProduct_mulVec_pos hw
      linarith
    exact hwz
  · intro hz
    unfold Lmat
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

lemma ker_Lbar_edge_zero {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) {v : Fin n → ℝ}
    (hv : LbarMat δ Sig D *ᵥ v = 0) :
    δ *ᵥ (matInvSqrt D *ᵥ v) = 0 := by
  have hL : Lmat δ Sig *ᵥ (matInvSqrt D *ᵥ v) = 0 := by
    rw [Lmat_mulVec_matInvSqrt (Sig := Sig) δ hD, hv, Matrix.mulVec_zero]
  exact (ker_Lmat_iff_delta_zero δ hSig (matInvSqrt D *ᵥ v)).mp hL

noncomputable def betaVec {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin m → ℝ) : Fin n → ℝ :=
  matInvSqrt D *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c))

lemma ker_Lbar_orthogonality {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSig : Sig.PosDef) (hD : D.PosDef) {v : Fin n → ℝ}
    (hv : LbarMat δ Sig D *ᵥ v = 0) (c : Fin m → ℝ) :
    v ⬝ᵥ betaVec δ Sig D c = 0 := by
  have hdelta : δ *ᵥ (matInvSqrt D *ᵥ v) = 0 :=
    ker_Lbar_edge_zero δ hSig hD hv
  have hsym : v ⬝ᵥ (matInvSqrt D *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) =
      (matInvSqrt D *ᵥ v) ⬝ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c)) := by
    have h := dot_mulVec_assoc (matInvSqrt D) v (δᵀ *ᵥ (Sig⁻¹ *ᵥ c))
    rw [matInvSqrt_transpose] at h
    exact h.symm
  unfold betaVec
  rw [hsym]
  have hassoc : (matInvSqrt D *ᵥ v) ⬝ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c)) =
      (δ *ᵥ (matInvSqrt D *ᵥ v)) ⬝ᵥ (Sig⁻¹ *ᵥ c) :=
    (dot_mulVec_assoc δ (matInvSqrt D *ᵥ v) (Sig⁻¹ *ᵥ c)).symm
  rw [hassoc, hdelta]
  simp

lemma matSqrt_mulVec_Dinv {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (w : Fin n → ℝ) :
    matSqrt D *ᵥ (D⁻¹ *ᵥ w) = matInvSqrt D *ᵥ w := by
  rw [Matrix.mulVec_mulVec, matSqrt_mul_inv_eq_matInvSqrt hD]

lemma Mmat_mulVec_eq {n : ℕ} (η : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    Mmat η A *ᵥ y = y - η • (A *ᵥ y) := by
  unfold Mmat
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma whitened_recursion_unpinned {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {η : ℝ} {x s ξ : ℕ → Fin n → ℝ} {γ : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = x t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t) • s t + ξ t) :
    ∀ t, matSqrt D *ᵥ x (t + 1) =
      Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ x t) +
        η • betaVec δ Sig D c +
        (η * γ t) • (matSqrt D *ᵥ s t) + matSqrt D *ᵥ ξ t := by
  intro t
  have hq : matSqrt D *ᵥ (D⁻¹ *ᵥ
      (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) =
      LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ x t) - betaVec δ Sig D c := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    rw [matSqrt_mulVec_Dinv_mulVec_Lmat (Sig := Sig) δ hD (x t)]
    unfold betaVec
    rw [matSqrt_mulVec_Dinv hD]
  let z : Fin n → ℝ := x t
  let q : Fin n → ℝ := D⁻¹ *ᵥ (Lmat δ Sig *ᵥ z - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))
  have hq' : matSqrt D *ᵥ q =
      LbarMat δ Sig D *ᵥ (matSqrt D *ᵥ z) - betaVec δ Sig D c := hq
  rw [hrec t]
  change matSqrt D *ᵥ ((z - η • q) + (η * γ t) • s t + ξ t) =
    Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ z) +
      η • betaVec δ Sig D c + (η * γ t) • (matSqrt D *ᵥ s t) +
        matSqrt D *ᵥ ξ t
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hq', smul_sub]
  rw [Mmat_mulVec_eq]
  abel

lemma dot_product_Mmat_kernel {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {v y : Fin n → ℝ} (hv : A *ᵥ v = 0) (η : ℝ) :
    v ⬝ᵥ (Mmat η A *ᵥ y) = v ⬝ᵥ y := by
  rw [Mmat_mulVec_eq]
  have hdot0 : v ⬝ᵥ (A *ᵥ y) = 0 := by
    have hsym : v ⬝ᵥ (A *ᵥ y) = (A *ᵥ v) ⬝ᵥ y := by
      have h := dot_mulVec_assoc A v y
      rw [show Aᵀ = A from by simpa [Matrix.IsHermitian] using hA] at h
      exact h.symm
    rw [hsym, hv]
    simp
  have hsmul : v ⬝ᵥ (η • (A *ᵥ y)) = η * (v ⬝ᵥ (A *ᵥ y)) := by
    rw [dotProduct_smul, smul_eq_mul]
  rw [dotProduct_sub, hsmul, hdot0, mul_zero, sub_zero]

lemma projected_increment {m n : ℕ} [NeZero n] (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hD : D.PosDef)
    {η : ℝ} {x s ξ : ℕ → Fin n → ℝ} {γ : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = x t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t) • s t + ξ t)
    {v : Fin n → ℝ} (hv : LbarMat δ Sig D *ᵥ v = 0) :
    ∀ t, v ⬝ᵥ (matSqrt D *ᵥ x (t + 1)) =
      v ⬝ᵥ (matSqrt D *ᵥ x t) +
        η * γ t * (v ⬝ᵥ (matSqrt D *ᵥ s t)) +
        v ⬝ᵥ (matSqrt D *ᵥ ξ t) := by
  intro t
  have hw := whitened_recursion_unpinned δ c hD hrec t
  have hA : (LbarMat δ Sig D).IsHermitian := LbarMat_isHermitian δ hSig hD
  have hβ : v ⬝ᵥ betaVec δ Sig D c = 0 := ker_Lbar_orthogonality δ hSig hD hv c
  have h1 : v ⬝ᵥ (Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ x t)) =
      v ⬝ᵥ (matSqrt D *ᵥ x t) := dot_product_Mmat_kernel hA hv η
  have h2 : v ⬝ᵥ (η • betaVec δ Sig D c) = 0 := by
    rw [dotProduct_smul, smul_eq_mul, hβ, mul_zero]
  calc v ⬝ᵥ (matSqrt D *ᵥ x (t + 1))
      = v ⬝ᵥ (Mmat η (LbarMat δ Sig D) *ᵥ (matSqrt D *ᵥ x t) +
          η • betaVec δ Sig D c + (η * γ t) • (matSqrt D *ᵥ s t) +
          matSqrt D *ᵥ ξ t) := by rw [hw]
    _ = v ⬝ᵥ (matSqrt D *ᵥ x t) +
          η * γ t * (v ⬝ᵥ (matSqrt D *ᵥ s t)) +
          v ⬝ᵥ (matSqrt D *ᵥ ξ t) := by
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, hβ,
            mul_zero, zero_add]
          ring

lemma projected_telescoping {m n : ℕ} [NeZero n] (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hD : D.PosDef)
    {η : ℝ} {x s ξ : ℕ → Fin n → ℝ} {γ : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = x t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t) • s t + ξ t)
    {v : Fin n → ℝ} (hv : LbarMat δ Sig D *ᵥ v = 0) :
    ∀ t, v ⬝ᵥ (matSqrt D *ᵥ x t - matSqrt D *ᵥ x 0) =
      ∑ j ∈ Finset.range t,
        (η * γ j * (v ⬝ᵥ (matSqrt D *ᵥ s j)) + v ⬝ᵥ (matSqrt D *ᵥ ξ j)) := by
  intro t
  induction t with
  | zero =>
    simp [dotProduct_zero]
  | succ t ih =>
    have hstep := projected_increment δ c hSig hD hrec (v := v) hv t
    rw [Finset.sum_range_succ]
    have hsplit : v ⬝ᵥ (matSqrt D *ᵥ x (t + 1) - matSqrt D *ᵥ x 0) =
        v ⬝ᵥ (matSqrt D *ᵥ x t - matSqrt D *ᵥ x 0) +
          (η * γ t * (v ⬝ᵥ (matSqrt D *ᵥ s t)) +
            v ⬝ᵥ (matSqrt D *ᵥ ξ t)) := by
      rw [dotProduct_sub, dotProduct_sub, hstep]
      ring
    rw [hsplit, ih]

def edgeW {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  δ *ᵥ x - c

noncomputable def edgeEnergy {m : ℕ} (Sig : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) : ℝ :=
  w ⬝ᵥ (Sig⁻¹ *ᵥ w)

lemma edgeEnergy_nonneg {m : ℕ} {Sig : Matrix (Fin m) (Fin m) ℝ}
    (hSig : Sig.PosDef) (w : Fin m → ℝ) : 0 ≤ edgeEnergy Sig w := by
  unfold edgeEnergy
  exact hSig.inv.posSemidef.dotProduct_mulVec_nonneg w

lemma edgeEnergy_eq_zero_iff {m : ℕ} {Sig : Matrix (Fin m) (Fin m) ℝ}
    (hSig : Sig.PosDef) (w : Fin m → ℝ) :
    edgeEnergy Sig w = 0 ↔ w = 0 := by
  constructor
  · intro hzero
    by_contra hw
    have hpos : 0 < edgeEnergy Sig w := by
      unfold edgeEnergy
      exact hSig.inv.dotProduct_mulVec_pos hw
    linarith
  · intro hw
    subst hw
    unfold edgeEnergy
    simp

lemma Lmat_mulVec_sub_rhs {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) (x : Fin n → ℝ) :
    Lmat δ Sig *ᵥ x - δᵀ *ᵥ (Sig⁻¹ *ᵥ c) =
      δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x - c)) := by
  have hL : Lmat δ Sig *ᵥ x = δᵀ *ᵥ (Sig⁻¹ *ᵥ (δ *ᵥ x)) := by
    unfold Lmat
    simp only [← Matrix.mulVec_mulVec]
  rw [hL, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]

noncomputable def Tmat {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - η • (δ * D⁻¹ * δᵀ * Sig⁻¹)

lemma Tmat_mulVec_eq {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (Sig : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (w : Fin m → ℝ) :
    Tmat δ Sig D η *ᵥ w =
      w - η • ((δ * D⁻¹ * δᵀ * Sig⁻¹) *ᵥ w) := by
  unfold Tmat
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma disagreement_recursion {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ}
    {η : ℝ} {x s ξ : ℕ → Fin n → ℝ} {γ : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = x t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t) • s t + ξ t) :
    ∀ t, edgeW δ c (x (t + 1)) =
      Tmat δ Sig D η *ᵥ edgeW δ c (x t) +
        (η * γ t) • (δ *ᵥ s t) + δ *ᵥ ξ t := by
  intro t
  have hvec : δ *ᵥ (D⁻¹ *ᵥ
      (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) =
      (δ * D⁻¹ * δᵀ * Sig⁻¹) *ᵥ edgeW δ c (x t) := by
    rw [Lmat_mulVec_sub_rhs]
    unfold edgeW
    simp only [← Matrix.mulVec_mulVec]
  have hδrec : δ *ᵥ (x (t + 1)) - c =
      δ *ᵥ x t - c -
        η • (δ *ᵥ (D⁻¹ *ᵥ
          (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c)))) +
        (η * γ t) • (δ *ᵥ s t) + δ *ᵥ ξ t := by
    rw [hrec t]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
    abel
  unfold edgeW at *
  rw [hδrec, hvec, Tmat_mulVec_eq]

noncomputable def altY {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (η γ0 : ℝ)
    (v : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => Mmat η A *ᵥ altY A η γ0 v t + (η * γ0 * (-1 : ℝ) ^ t) • v

lemma altY_parity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : A *ᵥ v = 0) (η γ0 : ℝ) :
    ∀ k : ℕ, altY A η γ0 v (2 * k) = 0 ∧
      altY A η γ0 v (2 * k + 1) = (η * γ0) • v := by
  intro k
  induction k with
  | zero =>
    constructor
    · simp [altY]
    · simp [altY]
  | succ k ih =>
    obtain ⟨hk0, hk1⟩ := ih
    have hMv : Mmat η A *ᵥ ((η * γ0) • v) = (η * γ0) • v := by
      rw [Mmat_mulVec_eq, Matrix.mulVec_smul, hv, smul_zero, smul_zero, sub_zero]
    have hneg : (η * γ0 * (-1 : ℝ)) • v = -((η * γ0) • v) := by
      have hcoef : η * γ0 * (-1 : ℝ) = -(η * γ0) := by ring
      rw [hcoef, neg_smul]
    constructor
    · have hstep : altY A η γ0 v (2 * (k + 1)) =
          Mmat η A *ᵥ altY A η γ0 v (2 * k + 1) +
            (η * γ0 * (-1 : ℝ) ^ (2 * k + 1)) • v := by
        have harg : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [harg, altY]
      rw [hstep, hk1]
      have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
      rw [Odd.neg_one_pow hodd, hMv, hneg, add_neg_cancel]
    · have hstep : altY A η γ0 v (2 * (k + 1) + 1) =
          Mmat η A *ᵥ altY A η γ0 v (2 * (k + 1)) +
            (η * γ0 * (-1 : ℝ) ^ (2 * (k + 1))) • v := by
        rw [altY]
      rw [hstep]
      have heven : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
      have hprev : altY A η γ0 v (2 * (k + 1)) = 0 := by
        have hstep2 : altY A η γ0 v (2 * (k + 1)) =
            Mmat η A *ᵥ altY A η γ0 v (2 * k + 1) +
              (η * γ0 * (-1 : ℝ) ^ (2 * k + 1)) • v := by
          have harg : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [harg, altY]
        have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
        rw [hstep2, hk1, Odd.neg_one_pow hodd, hMv, hneg, add_neg_cancel]
      rw [hprev, Even.neg_one_pow heven]
      simp

lemma altY_two_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : A *ᵥ v = 0) (η γ0 : ℝ) :
    ∀ k : ℕ, altY A η γ0 v (2 * k) = 0 :=
  fun k => (altY_parity hv η γ0 k).1

lemma altY_two_mul_add_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} (hv : A *ᵥ v = 0) (η γ0 : ℝ) :
    ∀ k : ℕ, altY A η γ0 v (2 * k + 1) = (η * γ0) • v :=
  fun k => (altY_parity hv η γ0 k).2

lemma alternating_pointwise_norm {n : ℕ} {v : Fin n → ℝ} (hv2 : e2 v = 1) :
    ∀ t : ℕ, e2 (((-1 : ℝ) ^ t) • v) = 1 := by
  intro t
  rw [e2_smul, hv2]
  have hsq : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
    have : ((-1 : ℝ) ^ t) ^ 2 = ((-1 : ℝ) ^ 2) ^ t := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    norm_num
  rw [hsq]
  ring

theorem alternating_sign_counterexample {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : A *ᵥ v = 0) (hv2 : e2 v = 1)
    {η γ0 : ℝ} (hη0 : 0 < η) (hγ0 : 0 < γ0) :
    (∀ t : ℕ, e2 (((-1 : ℝ) ^ t) • v) = 1) ∧
    (∑ j ∈ Finset.range 2, (η * γ0) • (((-1 : ℝ) ^ j) • v) = 0) ∧
    (¬ ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℕ,
      κ * (η * γ0 * t) ≤
        enorm (∑ j ∈ Finset.range t, (η * γ0) • (((-1 : ℝ) ^ j) • v))) ∧
    (∀ t : ℕ, e2 (altY A η γ0 v t) ≤ (η * γ0) ^ 2) := by
  refine ⟨alternating_pointwise_norm hv2, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  · rintro ⟨κ, hκpos, hκ⟩
    have h2 := hκ 2
    have hsum : (∑ j ∈ Finset.range 2, (η * γ0) • (((-1 : ℝ) ^ j) • v)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp
    rw [hsum] at h2
    simp only [enorm_zero] at h2
    norm_num at h2
    have hpos : 0 < κ * (η * γ0 * 2) := by positivity
    linarith
  · intro t
    have hpar : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := by
      use t / 2
      omega
    rcases hpar with ⟨k, rfl | rfl⟩
    · rw [altY_two_mul hv η γ0 k, e2_zero]
      exact sq_nonneg (η * γ0)
    · rw [altY_two_mul_add_one hv η γ0 k]
      rw [e2_smul, hv2]
      ring_nf
      linarith [sq_nonneg (η * γ0)]

section Stoch
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integral_eq_zero_of_condExp_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hint : Integrable f μ) (h : μ[f | m] =ᵐ[μ] 0) :
    ∫ ω, f ω ∂μ = 0 := by
  have hcond : (∫ ω, (μ[f | m]) ω ∂μ) = ∫ ω, f ω ∂μ :=
    integral_condExp (μ := μ) (m := m) (f := f) hm
  rw [← hcond]
  have hzero : (μ[f | m]) =ᵐ[μ] (fun _ : Ω => (0 : ℝ)) := by
    filter_upwards [h] with ω hω
    exact hω
  rw [integral_congr_ae hzero]
  simp

lemma stronglyMeasurable_dot_const {n : ℕ} {m' : MeasurableSpace Ω}
    {g : Ω → Fin n → ℝ}
    (hg : ∀ i, StronglyMeasurable[m'] (fun ω => g ω i)) (v : Fin n → ℝ) :
    StronglyMeasurable[m'] (fun ω => (g ω) ⬝ᵥ v) := by
  have hsum : StronglyMeasurable[m']
      (fun ω => ∑ i, g ω i * v i) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    have hc : StronglyMeasurable[m'] (fun _ : Ω => v i) := stronglyMeasurable_const
    exact (hg i).mul hc
  simpa [dotProduct] using hsum

lemma integral_dot_eq_zero_of_condExp_coord_zero (F : Filtration ℕ mΩ)
    {n t : ℕ} {g : Ω → Fin n → ℝ} {v : Fin n → ℝ}
    (hg_int : ∀ i, Integrable (fun ω => g ω i) μ)
    (hg_mean : ∀ i, μ[fun ω => g ω i | F t] =ᵐ[μ] 0) :
    ∫ ω, ((g ω) ⬝ᵥ v) ∂μ = 0 := by
  let term : Fin n → Ω → ℝ := fun i ω => g ω i * v i
  have hterm_int : ∀ i, Integrable (term i) μ := by
    intro i
    simpa [term] using (hg_int i).mul_const (v i)
  have hdot : (fun ω => (g ω) ⬝ᵥ v) = fun ω => ∑ i, term i ω := by
    funext ω
    simp [term, dotProduct]
  rw [hdot]
  change (∫ ω, ∑ i : Fin n, term i ω ∂μ) = 0
  rw [integral_finsetSum (s := Finset.univ) (f := term) (μ := μ)
    (fun i _ => hterm_int i)]
  apply Finset.sum_eq_zero
  intro i _
  have hzero_coord : (∫ ω, g ω i ∂μ) = 0 :=
    integral_eq_zero_of_condExp_zero (F.le t) (hg_int i) (hg_mean i)
  have hterm_eval : (∫ ω, term i ω ∂μ) = v i * (∫ ω, g ω i ∂μ) := by
    have hfun : term i = fun ω => v i * g ω i := by
      funext ω; simp [term, mul_comm]
    rw [hfun]
    exact integral_const_mul (μ := μ) (v i) (fun ω => g ω i)
  rw [hterm_eval, hzero_coord, mul_zero]

lemma integrable_of_sq_integrable {f : Ω → ℝ}
    (hsm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun ω => (f ω) ^ 2) μ) : Integrable f μ := by
  have hbound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ 1 + (f ω) ^ 2 := by
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ (|f ω| - 1) ^ 2 := sq_nonneg _
    have hsq : |f ω| ^ 2 = (f ω) ^ 2 := sq_abs (f ω)
    nlinarith [abs_nonneg (f ω), hsq, h0]
  have hint : Integrable (fun ω => 1 + (f ω) ^ 2) μ := by
    have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    refine (h1.add hf).congr ?_
    filter_upwards with ω
    simp
  exact Integrable.mono' hint hsm hbound

lemma dot_sq_le_e2 {n : ℕ} {v z : Fin n → ℝ} (hv2 : e2 v = 1) :
    (v ⬝ᵥ z) ^ 2 ≤ e2 z := by
  have hv_norm : enorm v = 1 := by
    unfold enorm
    rw [hv2]
    simp
  have h := abs_dot_le_enorm_mul_enorm v z
  rw [hv_norm, one_mul] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg (v ⬝ᵥ z)) h 2
  simpa [sq_abs, enorm_sq] using h2

lemma sq_integral_le_integral_sq {f : Ω → ℝ}
    (hint : Integrable f μ)
    (hint2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, f ω ∂μ
  have hexp : (fun ω => (f ω - c) ^ 2) =
      fun ω => (f ω) ^ 2 + (-2 * c) * f ω + c ^ 2 := by
    funext ω; ring
  have h2int : Integrable (fun ω => (f ω) ^ 2 + (-2 * c) * f ω) μ :=
    hint2.add (hint.const_mul (-2 * c))
  have h3int : Integrable (fun ω => (f ω) ^ 2 + (-2 * c) * f ω + c ^ 2) μ :=
    h2int.add (integrable_const (c ^ 2))
  have hnsq_int : Integrable (fun ω => (f ω - c) ^ 2) μ := by
    rw [hexp]
    exact h3int
  have hnonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hcalc : (∫ ω, (f ω - c) ^ 2 ∂μ) =
      (∫ ω, (f ω) ^ 2 ∂μ) + (-2 * c) * (∫ ω, f ω ∂μ) +
        c ^ 2 * μ.real Set.univ := by
    rw [hexp]
    have h_add1 : (∫ ω, ((f ω) ^ 2 + (-2 * c) * f ω) + c ^ 2 ∂μ) =
        (∫ ω, (f ω) ^ 2 + (-2 * c) * f ω ∂μ) + ∫ _ : Ω, c ^ 2 ∂μ := by
      have := integral_add h2int (integrable_const (c ^ 2) : Integrable (fun _ : Ω => c ^ 2) μ)
      simpa only [Pi.add_apply] using this
    rw [h_add1]
    have h_add2 : (∫ ω, (f ω) ^ 2 + (-2 * c) * f ω ∂μ) =
        (∫ ω, (f ω) ^ 2 ∂μ) + ∫ ω, (-2 * c) * f ω ∂μ := by
      have := integral_add hint2 (hint.const_mul (-2 * c))
      simpa only [Pi.add_apply] using this
    rw [h_add2]
    rw [integral_const_mul]
    rw [integral_const]
    rw [smul_eq_mul]
    ring
  rw [hcalc, probReal_univ, mul_one] at hnonneg
  dsimp [c] at hnonneg ⊢
  nlinarith

lemma whitened_noise_coord_integrable (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {ξ : Ω → Fin n → ℝ} {t : ℕ}
    (hξ_sm : ∀ i, StronglyMeasurable[F (t + 1)] (fun ω => ξ ω i))
    (hξ2_int : Integrable (fun ω => e2 (matSqrt D *ᵥ ξ ω)) μ) :
    ∀ i, Integrable (fun ω => (matSqrt D *ᵥ ξ ω) i) μ := by
  have hξw_sm : ∀ i, StronglyMeasurable[mΩ]
      (fun ω => (matSqrt D *ᵥ ξ ω) i) := by
    intro i
    exact (stronglyMeasurable_coord_mulVec (m' := F (t + 1))
      (A := matSqrt D) (f := ξ) hξ_sm i).mono (F.le (t + 1))
  intro i
  exact integrable_coord_of_e2 hξ2_int (fun j => (hξw_sm j).aestronglyMeasurable) i

lemma whitened_noise_condExp_coord_zero (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {ξ : Ω → Fin n → ℝ} {t : ℕ}
    (hξ_sm : ∀ i, StronglyMeasurable[F (t + 1)] (fun ω => ξ ω i))
    (hξ_mean : ∀ i, μ[fun ω => ξ ω i | F t] =ᵐ[μ] 0)
    (hξ2_int : Integrable (fun ω => e2 (matSqrt D *ᵥ ξ ω)) μ) :
    ∀ i, μ[fun ω => (matSqrt D *ᵥ ξ ω) i | F t] =ᵐ[μ] 0 := by
  have hξw_sm : ∀ i, StronglyMeasurable[mΩ]
      (fun ω => (matSqrt D *ᵥ ξ ω) i) := by
    intro i
    exact (stronglyMeasurable_coord_mulVec (m' := F (t + 1))
      (A := matSqrt D) (f := ξ) hξ_sm i).mono (F.le (t + 1))
  have hξw_ae : ∀ i, AEStronglyMeasurable
      (fun ω => (matSqrt D *ᵥ ξ ω) i) μ :=
    fun i => (hξw_sm i).aestronglyMeasurable
  have hprimal_int : ∀ i, Integrable (fun ω => ξ ω i) μ :=
    fun i => integrable_primal_coord_of_whitened (μ := μ) hD hξ2_int hξw_ae i
  intro i
  exact condExp_mulVec_coord_eq_zero (μ := μ) (A := matSqrt D) (f := ξ)
    (m' := F t) hprimal_int hξ_mean i

lemma integral_whitened_noise_dot_zero (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {ξ : Ω → Fin n → ℝ} {t : ℕ} {v : Fin n → ℝ}
    (hξ_sm : ∀ i, StronglyMeasurable[F (t + 1)] (fun ω => ξ ω i))
    (hξ_mean : ∀ i, μ[fun ω => ξ ω i | F t] =ᵐ[μ] 0)
    (hξ2_int : Integrable (fun ω => e2 (matSqrt D *ᵥ ξ ω)) μ) :
    ∫ ω, ((matSqrt D *ᵥ ξ ω) ⬝ᵥ v) ∂μ = 0 := by
  have hint := whitened_noise_coord_integrable (μ := μ) F hξ_sm hξ2_int
  have hmean := whitened_noise_condExp_coord_zero (μ := μ) F hD hξ_sm hξ_mean hξ2_int
  exact integral_dot_eq_zero_of_condExp_coord_zero F hint hmean

lemma integrable_control_term (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {γmax : ℝ} (hγmax : 0 ≤ γmax)
    {s : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ} {v : Fin n → ℝ}
    (hv2 : e2 v = 1)
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ,
      normD D (s t ω) ≤ 1 ∧ |γ t ω| ≤ γmax)
    (t : ℕ) :
    Integrable (fun ω => γ t ω * ((matSqrt D *ᵥ s t ω) ⬝ᵥ v)) μ := by
  have hv_norm : enorm v = 1 := by
    unfold enorm; rw [hv2]; simp
  have hs_amb : ∀ i, StronglyMeasurable[mΩ] (fun ω => s t ω i) :=
    fun i => (hs_sm t i).mono (F.le t)
  have hst_sm : ∀ i, StronglyMeasurable[mΩ]
      (fun ω => (matSqrt D *ᵥ s t ω) i) :=
    fun i => stronglyMeasurable_coord_mulVec (m' := mΩ) (A := matSqrt D)
      (f := s t) hs_amb i
  have hinner_sm : StronglyMeasurable[mΩ]
      (fun ω => (matSqrt D *ᵥ s t ω) ⬝ᵥ v) :=
    stronglyMeasurable_dot_const hst_sm v
  have hγ_amb : StronglyMeasurable[mΩ] (fun ω => γ t ω) := (hγ_sm t).mono (F.le t)
  have hmeas : AEStronglyMeasurable
      (fun ω => γ t ω * ((matSqrt D *ᵥ s t ω) ⬝ᵥ v)) μ :=
    (hγ_amb.mul hinner_sm).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂μ, ‖γ t ω * ((matSqrt D *ᵥ s t ω) ⬝ᵥ v)‖ ≤ γmax := by
    filter_upwards [hctrl t] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    have hinner := abs_dot_le_enorm_mul_enorm (matSqrt D *ᵥ s t ω) v
    have hst_norm : enorm (matSqrt D *ᵥ s t ω) = normD D (s t ω) :=
      enorm_matSqrt_eq_normD hD (s t ω)
    rw [hv_norm, hst_norm, mul_one] at hinner
    have hinner_le_one : |(matSqrt D *ᵥ s t ω) ⬝ᵥ v| ≤ 1 :=
      hinner.trans hω.1
    have h1 : |γ t ω| * |(matSqrt D *ᵥ s t ω) ⬝ᵥ v| ≤ γmax * 1 := by
      apply mul_le_mul hω.2 hinner_le_one (abs_nonneg _) hγmax
    nlinarith
  exact Integrable.of_bound hmeas γmax hbound

end Stoch

section Drift
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem II.6.1: signed fixed-direction kernel persistence yields quadratic
drift with explicit constant `κ²`. -/
theorem quadratic_drift_fixed_direction
    (F : Filtration ℕ mΩ)
    {m n : ℕ} [NeZero n] {δ : Matrix (Fin m) (Fin n) ℝ}
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin m → ℝ) (hSig : Sig.PosDef) (hD : D.PosDef)
    {η γmax γ0 κ σξ : ℝ}
    (hη0 : 0 < η) (hγmax : 0 ≤ γmax) (hγ0 : 0 < γ0) (hκ : 0 < κ)
    (hσξ : 0 ≤ σξ)
    {x s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t ω) • s t ω + ξ t ω)
    (hx_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => x t ω i))
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ,
      normD D (s t ω) ≤ 1 ∧ |γ t ω| ≤ γmax)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => normD D (ξ t ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ)
    (hdisp_int : ∀ t, Integrable
      (fun ω => e2 (matSqrt D *ᵥ (x t ω - x 0 ω))) μ)
    {v : Fin n → ℝ} (hvker : LbarMat δ Sig D *ᵥ v = 0) (hv2 : e2 v = 1)
    (hpersist : ∀ t, ∀ᵐ ω ∂μ,
      γ0 * κ ≤ γ t ω * ((matSqrt D *ᵥ s t ω) ⬝ᵥ v)) :
    ∀ t : ℕ, ∫ ω, e2 (matSqrt D *ᵥ (x t ω - x 0 ω)) ∂μ ≥
      (t : ℝ) ^ 2 * η ^ 2 * γ0 ^ 2 * κ ^ 2 := by
  classical
  let φ : ℕ → Ω → ℝ := fun t ω =>
    v ⬝ᵥ (matSqrt D *ᵥ (x t ω - x 0 ω))
  have hφ_tel : ∀ t ω, φ t ω = ∑ j ∈ Finset.range t,
      (η * γ j ω * (v ⬝ᵥ (matSqrt D *ᵥ s j ω)) +
        v ⬝ᵥ (matSqrt D *ᵥ ξ j ω)) := by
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
    have htel := projected_telescoping δ c hSig hD (η := η)
      (x := xω) (s := sω) (ξ := ξω) (γ := γω) hrecω (v := v) hvker t
    have hsub : matSqrt D *ᵥ xω t - matSqrt D *ᵥ xω 0 =
        matSqrt D *ᵥ (xω t - xω 0) := by
      rw [← Matrix.mulVec_sub]
    rw [hsub] at htel
    simpa [φ, xω, sω, ξω, γω] using htel
  have hφ_sm : ∀ t, StronglyMeasurable[mΩ] (fun ω => φ t ω) := by
    intro t
    have hz_sm : ∀ i, StronglyMeasurable[mΩ]
        (fun ω => (matSqrt D *ᵥ (x t ω - x 0 ω)) i) := by
      intro i
      apply stronglyMeasurable_coord_mulVec (m' := mΩ) (A := matSqrt D)
        (f := fun ω => x t ω - x 0 ω)
      intro j
      have hxt : StronglyMeasurable[mΩ] (fun ω => x t ω j) :=
        (hx_sm t j).mono (F.le t)
      have hx0 : StronglyMeasurable[mΩ] (fun ω => x 0 ω j) :=
        (hx_sm 0 j).mono (F.le 0)
      have hsub : (fun ω : Ω => (x t ω - x 0 ω) j) =
          (fun ω => x t ω j) - (fun ω => x 0 ω j) := by
        funext ω; rfl
      rw [hsub]
      exact hxt.sub hx0
    have hleft : StronglyMeasurable[mΩ]
        (fun ω => v ⬝ᵥ (matSqrt D *ᵥ (x t ω - x 0 ω))) := by
      have h := stronglyMeasurable_dot_const hz_sm v
      convert h using 1
      funext ω
      exact dotProduct_comm v _
    simpa [φ] using hleft
  have hφ2_int : ∀ t, Integrable (fun ω => (φ t ω) ^ 2) μ := by
    intro t
    have hbound : ∀ᵐ ω ∂μ,
        ‖(φ t ω) ^ 2‖ ≤ e2 (matSqrt D *ᵥ (x t ω - x 0 ω)) := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact dot_sq_le_e2 hv2 (z := matSqrt D *ᵥ (x t ω - x 0 ω))
    have hsq_sm : StronglyMeasurable[mΩ] (fun ω => (φ t ω) ^ 2) := by
      have h : StronglyMeasurable[mΩ] (fun ω => (φ t ω) * (φ t ω)) :=
        (hφ_sm t).mul (hφ_sm t)
      simpa [sq] using h
    exact Integrable.mono' (hdisp_int t) hsq_sm.aestronglyMeasurable hbound
  have hφ_int : ∀ t, Integrable (fun ω => φ t ω) μ := fun t =>
    integrable_of_sq_integrable (hφ_sm t).aestronglyMeasurable (hφ2_int t)
  let ctrl : ℕ → Ω → ℝ := fun j ω =>
    γ j ω * ((matSqrt D *ᵥ s j ω) ⬝ᵥ v)
  let noise : ℕ → Ω → ℝ := fun j ω =>
    (matSqrt D *ᵥ ξ j ω) ⬝ᵥ v
  have hctrl_int : ∀ j, Integrable (ctrl j) μ := fun j =>
    integrable_control_term F hD hγmax (s := s) (γ := γ) (v := v)
      hv2 hs_sm hγ_sm hctrl j
  have hnoise_const_int : Integrable (fun _ : Ω => e2 v) μ := by
    rw [hv2]
    exact integrable_const (1 : ℝ)
  have hnoise_int : ∀ j, Integrable (noise j) μ := by
    intro j
    have hg_int := whitened_noise_coord_integrable (μ := μ) F (hξ_sm j) (hξ2_int j)
    have hg_ae : ∀ i, AEStronglyMeasurable
        (fun ω => (matSqrt D *ᵥ ξ j ω) i) μ :=
      fun i => (hg_int i).aestronglyMeasurable
    have hv_ae : ∀ i, AEStronglyMeasurable (fun _ : Ω => v i) μ :=
      fun i => stronglyMeasurable_const.aestronglyMeasurable
    exact integrable_dot_of_e2 (hξ2_int j) hnoise_const_int hg_ae hv_ae
  have hnoise_zero : ∀ j, (∫ ω, noise j ω ∂μ) = 0 := fun j =>
    integral_whitened_noise_dot_zero (μ := μ) F hD (hξ_sm j) (hξ_mean j) (hξ2_int j)
  have hφ_integral : ∀ t, (∫ ω, φ t ω ∂μ) =
      η * ∑ j ∈ Finset.range t, (∫ ω, ctrl j ω ∂μ) := by
    intro t
    have hterm_eq : ∀ ω, φ t ω = ∑ j ∈ Finset.range t,
        (η * ctrl j ω + noise j ω) := by
      intro ω
      rw [hφ_tel t ω]
      apply Finset.sum_congr rfl
      intro j hj
      have hcomm : v ⬝ᵥ (matSqrt D *ᵥ s j ω) =
          (matSqrt D *ᵥ s j ω) ⬝ᵥ v := dotProduct_comm _ _
      have hcomm2 : v ⬝ᵥ (matSqrt D *ᵥ ξ j ω) =
          (matSqrt D *ᵥ ξ j ω) ⬝ᵥ v := dotProduct_comm _ _
      rw [hcomm, hcomm2]
      simp only [ctrl, noise]
      ring
    calc (∫ ω, φ t ω ∂μ)
        = ∫ ω, ∑ j ∈ Finset.range t, (η * ctrl j ω + noise j ω) ∂μ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hterm_eq
      _ = ∑ j ∈ Finset.range t, ∫ ω, (η * ctrl j ω + noise j ω) ∂μ := by
            apply integral_finsetSum
            intro j hj
            have hηc : Integrable (fun ω => η * ctrl j ω) μ :=
              (hctrl_int j).const_mul η
            exact hηc.add (hnoise_int j)
      _ = ∑ j ∈ Finset.range t, (η * (∫ ω, ctrl j ω ∂μ) + ∫ ω, noise j ω ∂μ) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hηc : Integrable (fun ω => η * ctrl j ω) μ :=
              (hctrl_int j).const_mul η
            have h1 : (∫ ω, η * ctrl j ω + noise j ω ∂μ) =
                (∫ ω, η * ctrl j ω ∂μ) + ∫ ω, noise j ω ∂μ := by
              have := integral_add hηc (hnoise_int j)
              simpa only [Pi.add_apply] using this
            rw [h1, integral_const_mul]
      _ = η * ∑ j ∈ Finset.range t, (∫ ω, ctrl j ω ∂μ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [hnoise_zero j, add_zero]
  have hctrl_lower : ∀ j, γ0 * κ ≤ (∫ ω, ctrl j ω ∂μ) := by
    intro j
    have hconst_int : Integrable (fun _ : Ω => γ0 * κ) μ := integrable_const _
    have hmono := integral_mono_ae hconst_int (hctrl_int j) (hpersist j)
    have hconst_eval : (∫ _ : Ω, γ0 * κ ∂μ) = γ0 * κ := by
      rw [integral_const, probReal_univ]
      simp
    linarith
  have hφ_expected_ge : ∀ t : ℕ,
      (t : ℝ) * (η * (γ0 * κ)) ≤ (∫ ω, φ t ω ∂μ) := by
    intro t
    rw [hφ_integral t]
    have hsum_le : (t : ℝ) * (γ0 * κ) ≤
        ∑ j ∈ Finset.range t, (∫ ω, ctrl j ω ∂μ) := by
      have h := Finset.sum_le_sum (s := Finset.range t)
        (fun j _ => hctrl_lower j)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
    have hmul := mul_le_mul_of_nonneg_left hsum_le hη0.le
    calc (t : ℝ) * (η * (γ0 * κ))
        = η * ((t : ℝ) * (γ0 * κ)) := by ring
      _ ≤ η * ∑ j ∈ Finset.range t, (∫ ω, ctrl j ω ∂μ) := hmul
  intro t
  let z : Ω → Fin n → ℝ := fun ω => matSqrt D *ᵥ (x t ω - x 0 ω)
  have hpath : ∀ᵐ ω ∂μ, (φ t ω) ^ 2 ≤ e2 (z ω) := by
    filter_upwards with ω
    exact dot_sq_le_e2 hv2 (z := z ω)
  have hmono1 : (∫ ω, (φ t ω) ^ 2 ∂μ) ≤ ∫ ω, e2 (z ω) ∂μ :=
    integral_mono_ae (hφ2_int t) (hdisp_int t) hpath
  have hmono2 : (∫ ω, φ t ω ∂μ) ^ 2 ≤ ∫ ω, (φ t ω) ^ 2 ∂μ :=
    sq_integral_le_integral_sq (hφ_int t) (hφ2_int t)
  have hge' : (t : ℝ) * η * γ0 * κ ≤ ∫ ω, φ t ω ∂μ := by
    have h := hφ_expected_ge t
    have hEq : (t : ℝ) * (η * (γ0 * κ)) = (t : ℝ) * η * γ0 * κ := by ring
    linarith
  have hnonneg : 0 ≤ (t : ℝ) * η * γ0 * κ := by positivity
  have hsq_ge : ((t : ℝ) * η * γ0 * κ) ^ 2 ≤ (∫ ω, φ t ω ∂μ) ^ 2 :=
    pow_le_pow_left₀ hnonneg hge' 2
  have hfinal : ((t : ℝ) * η * γ0 * κ) ^ 2 ≤ ∫ ω, e2 (z ω) ∂μ :=
    hsq_ge.trans (hmono2.trans hmono1)
  have htarget : (t : ℝ) ^ 2 * η ^ 2 * γ0 ^ 2 * κ ^ 2 =
      ((t : ℝ) * η * γ0 * κ) ^ 2 := by ring
  rw [htarget]
  simpa [z, ge_iff_le] using hfinal

end Drift

section ZeroDisagreement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma disagreement_recursion_pointwise {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {x s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t ω) • s t ω + ξ t ω) :
    ∀ t ω, edgeW δ c (x (t + 1) ω) =
      Tmat δ Sig D η *ᵥ edgeW δ c (x t ω) +
        (η * γ t ω) • (δ *ᵥ s t ω) + δ *ᵥ ξ t ω := by
  intro t ω
  let xω : ℕ → Fin n → ℝ := fun u => x u ω
  let sω : ℕ → Fin n → ℝ := fun u => s u ω
  let ξω : ℕ → Fin n → ℝ := fun u => ξ u ω
  let γω : ℕ → ℝ := fun u => γ u ω
  have hrecω : ∀ u, xω (u + 1) = xω u -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xω u - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γω u) • sω u + ξω u := by
    intro u; simpa [xω, sω, ξω, γω] using hrec u ω
  simpa [xω, sω, ξω, γω] using disagreement_recursion δ c
    (Sig := Sig) (D := D) (η := η) hrecω t

lemma adds_zero_disagreement_det {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {x xe s ξ : ℕ → Fin n → ℝ} {γ : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = x t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t) • s t + ξ t)
    (hempty : ∀ t, xe (t + 1) = xe t -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xe t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) + ξ t)
    (hx0 : x 0 = xe 0)
    (hker : ∀ t, δ *ᵥ s t = 0) :
    ∀ t, edgeW δ c (x t) = edgeW δ c (xe t) := by
  have hxrec : ∀ t, edgeW δ c (x (t + 1)) =
      Tmat δ Sig D η *ᵥ edgeW δ c (x t) + δ *ᵥ ξ t := by
    intro t
    have h := disagreement_recursion δ c (Sig := Sig) (D := D) (η := η) hrec t
    rw [hker t, smul_zero, add_zero] at h
    exact h
  have herec : ∀ t, edgeW δ c (xe (t + 1)) =
      Tmat δ Sig D η *ᵥ edgeW δ c (xe t) + δ *ᵥ ξ t := by
    intro t
    have hrec' : ∀ t, xe (t + 1) = xe t -
        η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xe t - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
        (η * (fun _ => (0 : ℝ)) t) • (fun _ => (0 : Fin n → ℝ)) t + ξ t := by
      intro u; simpa using hempty u
    have h := disagreement_recursion δ c (Sig := Sig) (D := D) (η := η)
      (x := xe) (s := fun _ => (0 : Fin n → ℝ)) (γ := fun _ => (0 : ℝ)) hrec' t
    simpa using h
  intro t
  induction t with
  | zero =>
    unfold edgeW
    rw [hx0]
  | succ t ih =>
    rw [hxrec t, herec t, ih]

theorem adds_zero_disagreement {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {x xe s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t ω) • s t ω + ξ t ω)
    (hempty : ∀ t ω, xe (t + 1) ω = xe t ω -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xe t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) + ξ t ω)
    (hx0 : ∀ ω, x 0 ω = xe 0 ω)
    (hker : ∀ t ω, δ *ᵥ s t ω = 0) :
    ∀ t ω, edgeW δ c (x t ω) = edgeW δ c (xe t ω) := by
  intro t ω
  let xω : ℕ → Fin n → ℝ := fun u => x u ω
  let xeω : ℕ → Fin n → ℝ := fun u => xe u ω
  let sω : ℕ → Fin n → ℝ := fun u => s u ω
  let ξω : ℕ → Fin n → ℝ := fun u => ξ u ω
  let γω : ℕ → ℝ := fun u => γ u ω
  have hrecω : ∀ u, xω (u + 1) = xω u -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xω u - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γω u) • sω u + ξω u := by
    intro u; simpa [xω, sω, ξω, γω] using hrec u ω
  have hemptyω : ∀ u, xeω (u + 1) = xeω u -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xeω u - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) + ξω u := by
    intro u; simpa [xeω, ξω] using hempty u ω
  have hkerω : ∀ u, δ *ᵥ sω u = 0 := by
    intro u; simpa [sω] using hker u ω
  have hx0ω : xω 0 = xeω 0 := by simpa [xω, xeω] using hx0 ω
  have h := adds_zero_disagreement_det δ c (Sig := Sig) (D := D) (η := η)
    hrecω hemptyω hx0ω hkerω t
  simpa [xω, xeω] using h

theorem total_zero_edge_iff {m n : ℕ} (δ : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosDef) {η : ℝ}
    {x s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t ω) • s t ω + ξ t ω)
    (hker : ∀ t, ∀ᵐ ω ∂μ, δ *ᵥ s t ω = 0) :
    (∀ t, ∀ᵐ ω ∂μ, edgeEnergy Sig (edgeW δ c (x t ω)) = 0) ↔
      (∀ᵐ ω ∂μ, edgeW δ c (x 0 ω) = 0) ∧
      (∀ t, ∀ᵐ ω ∂μ, δ *ᵥ ξ t ω = 0) := by
  have hwrec_all := disagreement_recursion_pointwise δ c (Sig := Sig) (D := D)
    (η := η) hrec
  have hwrec : ∀ t, ∀ᵐ ω ∂μ,
      edgeW δ c (x (t + 1) ω) =
        Tmat δ Sig D η *ᵥ edgeW δ c (x t ω) + δ *ᵥ ξ t ω := by
    intro t
    filter_upwards [hker t] with ω hk
    have h := hwrec_all t ω
    rw [hk, smul_zero, add_zero] at h
    exact h
  constructor
  · intro hE
    constructor
    · filter_upwards [hE 0] with ω hω
      exact (edgeEnergy_eq_zero_iff hSig (edgeW δ c (x 0 ω))).mp hω
    · intro t
      filter_upwards [hE t, hE (t + 1), hwrec t] with ω hEt hEt1 hr
      have hwt : edgeW δ c (x t ω) = 0 :=
        (edgeEnergy_eq_zero_iff hSig (edgeW δ c (x t ω))).mp hEt
      have hwt1 : edgeW δ c (x (t + 1) ω) = 0 :=
        (edgeEnergy_eq_zero_iff hSig (edgeW δ c (x (t + 1) ω))).mp hEt1
      rw [hwt, Matrix.mulVec_zero, zero_add] at hr
      rw [hwt1] at hr
      exact hr.symm
  · rintro ⟨hw0, hξ⟩
    have hwzero : ∀ t, ∀ᵐ ω ∂μ, edgeW δ c (x t ω) = 0 := by
      intro t
      induction t with
      | zero => exact hw0
      | succ t ih =>
        filter_upwards [ih, hξ t, hwrec t] with ω hwt hξt hr
        rw [hwt, hξt, Matrix.mulVec_zero, zero_add] at hr
        simpa using hr
    intro t
    filter_upwards [hwzero t] with ω hω
    rw [edgeEnergy_eq_zero_iff hSig]
    exact hω

end ZeroDisagreement

section Projection

lemma exists_kernel_projection {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (∀ z, enorm (P *ᵥ z) ≤ enorm z) ∧
      (∀ z, P *ᵥ (A *ᵥ z) = 0) ∧
      (∀ v, A *ᵥ v = 0 → P *ᵥ v = v) ∧
      (∀ β, (∀ v, A *ᵥ v = 0 → v ⬝ᵥ β = 0) → P *ᵥ β = 0) := by
  classical
  obtain ⟨U, hUU, hUUt, hAeq⟩ := spectral_decomp hA
  let lam : Fin n → ℝ := hA.eigenvalues
  let e : Fin n → ℝ := fun i => if lam i = 0 then (1 : ℝ) else 0
  let P : Matrix (Fin n) (Fin n) ℝ := U * diagonal e * Uᵀ
  have hP_mulVec : ∀ z : Fin n → ℝ,
      P *ᵥ z = U *ᵥ (diagonal e *ᵥ (Uᵀ *ᵥ z)) := by
    intro z
    simp only [P]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hAz : ∀ z : Fin n → ℝ,
      A *ᵥ z = U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ z)) := by
    intro z
    have hAeq' : A = U * diagonal lam * Uᵀ := hAeq
    rw [hAeq']
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hUteq : ∀ X : Fin n → ℝ, Uᵀ *ᵥ (U *ᵥ X) = X := by
    intro X
    rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hP_mulVec z]
    have horth : enorm (U *ᵥ (diagonal e *ᵥ (Uᵀ *ᵥ z))) =
        enorm (diagonal e *ᵥ (Uᵀ *ᵥ z)) :=
      enorm_mulVec_of_transpose_mul hUUt _
    rw [horth]
    have hUte2 : e2 (Uᵀ *ᵥ z) = e2 z := by
      have hUU' : (Uᵀ)ᵀ * Uᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
        simpa using hUU
      exact e2_mulVec_of_transpose_mul (U := Uᵀ) hUU' z
    unfold enorm
    rw [← hUte2]
    apply Real.sqrt_le_sqrt
    rw [e2_diagonal_mulVec, e2_eq_sum_sq]
    apply Finset.sum_le_sum
    intro i _
    have hei : (e i) ^ 2 ≤ 1 := by
      unfold e
      split_ifs <;> norm_num
    have hwi : 0 ≤ ((Uᵀ *ᵥ z) i) ^ 2 := sq_nonneg _
    nlinarith
  · intro z
    let w : Fin n → ℝ := Uᵀ *ᵥ z
    have hzero : diagonal e *ᵥ (diagonal lam *ᵥ w) = 0 := by
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      change e i * (lam i * w i) = 0
      by_cases h : lam i = 0 <;> simp [e, h]
    calc P *ᵥ (A *ᵥ z)
        = P *ᵥ (U *ᵥ (diagonal lam *ᵥ w)) := by rw [hAz z]
      _ = U *ᵥ (diagonal e *ᵥ (Uᵀ *ᵥ (U *ᵥ (diagonal lam *ᵥ w)))) := by
            rw [hP_mulVec]
      _ = U *ᵥ (diagonal e *ᵥ (diagonal lam *ᵥ w)) := by
            rw [hUteq (diagonal lam *ᵥ w)]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  · intro v hv
    let w : Fin n → ℝ := Uᵀ *ᵥ v
    have hzeroU : U *ᵥ (diagonal lam *ᵥ w) = 0 := by
      rw [← hAz v, hv]
    have hzw : diagonal lam *ᵥ w = 0 := by
      have h := congrArg (fun y => Uᵀ *ᵥ y) hzeroU
      simp only [Matrix.mulVec_zero] at h
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec] at h
      exact h
    have hew : diagonal e *ᵥ w = w := by
      ext i
      simp only [Matrix.mulVec_diagonal]
      have hcoord := congr_fun hzw i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hcoord
      by_cases h : lam i = 0
      · simp [e, h]
      · have hwi : w i = 0 := by
          have hmul : lam i * w i = 0 := hcoord
          exact (mul_eq_zero.mp hmul).resolve_left h
        simp [e, h, hwi]
    calc P *ᵥ v = U *ᵥ (diagonal e *ᵥ (Uᵀ *ᵥ v)) := hP_mulVec v
      _ = U *ᵥ w := by rw [hew]
      _ = U *ᵥ (Uᵀ *ᵥ v) := rfl
      _ = (U * Uᵀ) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = v := by rw [hUU, Matrix.one_mulVec]
  · intro β hβ
    let w : Fin n → ℝ := Uᵀ *ᵥ β
    have hew : diagonal e *ᵥ w = 0 := by
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases h : lam i = 0
      · have hei : e i = 1 := by simp [e, h]
        rw [hei, one_mul]
        let v : Fin n → ℝ := U *ᵥ (Pi.single i (1 : ℝ))
        have hker : A *ᵥ v = 0 := by
          have hinner : Uᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
            simp only [v]
            rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
          have hdiag : diagonal lam *ᵥ (Pi.single i (1 : ℝ)) = 0 := by
            ext j
            simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
            by_cases hji : j = i
            · subst hji
              simp [h]
            · simp [Pi.single_apply, hji]
          calc A *ᵥ v = U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ v)) := hAz v
            _ = U *ᵥ (diagonal lam *ᵥ (Pi.single i (1 : ℝ))) := by rw [hinner]
            _ = 0 := by rw [hdiag, Matrix.mulVec_zero]
        have hdot : v ⬝ᵥ β = w i := by
          calc v ⬝ᵥ β = (U *ᵥ (Pi.single i (1 : ℝ))) ⬝ᵥ β := rfl
            _ = (Pi.single i (1 : ℝ)) ⬝ᵥ (Uᵀ *ᵥ β) :=
                dot_mulVec_assoc U (Pi.single i (1 : ℝ)) β
            _ = w i := by
                simp [w, dotProduct, Pi.single_apply]
        have hwi : w i = 0 := by
          have h0 := hβ v hker
          rw [hdot] at h0
          exact h0
        rw [hwi]
      · have hei : e i = 0 := by simp [e, h]
        rw [hei, zero_mul]
    calc P *ᵥ β = U *ᵥ (diagonal e *ᵥ (Uᵀ *ᵥ β)) := hP_mulVec β
      _ = U *ᵥ (diagonal e *ᵥ w) := rfl
      _ = 0 := by rw [hew, Matrix.mulVec_zero]

end Projection

lemma sum_dot_eq_sum_dot {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin n → ℝ) (w : Fin n → ℝ) :
    (∑ i ∈ s, v i) ⬝ᵥ w = ∑ i ∈ s, (v i ⬝ᵥ w) := by
  simp only [dotProduct, Finset.sum_apply]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]

lemma e2_sum_range {n : ℕ} (v : ℕ → Fin n → ℝ) (t : ℕ) :
    e2 (∑ j ∈ Finset.range t, v j) =
      (∑ j ∈ Finset.range t, e2 (v j)) +
        2 * ∑ j ∈ Finset.range t,
          ∑ k ∈ Finset.range j, (v k ⬝ᵥ v j) := by
  induction t with
  | zero =>
    simp [e2_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, e2_add_eq, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdot : (∑ j ∈ Finset.range t, v j) ⬝ᵥ v t =
        ∑ k ∈ Finset.range t, (v k ⬝ᵥ v t) :=
      sum_dot_eq_sum_dot (Finset.range t) v (v t)
    rw [hdot]
    ring

section AccumNoise
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma condExp_e2_whitened_le_of_normD (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {ξ : Ω → Fin n → ℝ} {t : ℕ} {σξ : ℝ}
    (hξ_mom : μ[fun ω => normD D (ξ ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2) :
    μ[fun ω => e2 (matSqrt D *ᵥ ξ ω) | F t] ≤ᵐ[μ] fun _ => σξ ^ 2 := by
  have hcongr : μ[fun ω => e2 (matSqrt D *ᵥ ξ ω) | F t] =ᵐ[μ]
      μ[fun ω => normD D (ξ ω) ^ 2 | F t] := by
    apply MeasureTheory.condExp_congr_ae
    filter_upwards with ω
    exact (normD_sq_eq_e2_matSqrt hD (ξ ω)).symm
  exact (Filter.EventuallyEq.le hcongr).trans hξ_mom

lemma integral_whitened_e2_le_sigma (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {ξ : Ω → Fin n → ℝ} {t : ℕ} {σξ : ℝ}
    (hξ_mom : μ[fun ω => normD D (ξ ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hξ2_int : Integrable (fun ω => e2 (matSqrt D *ᵥ ξ ω)) μ) :
    ∫ ω, e2 (matSqrt D *ᵥ ξ ω) ∂μ ≤ σξ ^ 2 := by
  have hcond := condExp_e2_whitened_le_of_normD F hD hξ_mom
  have h1 : (∫ ω, e2 (matSqrt D *ᵥ ξ ω) ∂μ) =
      ∫ ω, (μ[fun ω => e2 (matSqrt D *ᵥ ξ ω) | F t]) ω ∂μ :=
    (integral_condExp (μ := μ) (m := F t)
      (f := fun ω => e2 (matSqrt D *ᵥ ξ ω)) (F.le t)).symm
  rw [h1]
  have hmono := integral_mono_ae integrable_condExp
    (integrable_const (σξ ^ 2)) hcond
  have hconst : (∫ _ : Ω, σξ ^ 2 ∂μ) = σξ ^ 2 := by
    rw [integral_const, probReal_univ]
    simp
  linarith

lemma integrable_dot_whitened_noise (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Ω → Fin n → ℝ} {j k : ℕ}
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ) :
    Integrable (fun ω => (matSqrt D *ᵥ ξ j ω) ⬝ᵥ (matSqrt D *ᵥ ξ k ω)) μ := by
  have hj_int := whitened_noise_coord_integrable (μ := μ) F (hξ_sm j) (hξ2_int j)
  have hk_int := whitened_noise_coord_integrable (μ := μ) F (hξ_sm k) (hξ2_int k)
  have hj_ae : ∀ i, AEStronglyMeasurable (fun ω => (matSqrt D *ᵥ ξ j ω) i) μ :=
    fun i => (hj_int i).aestronglyMeasurable
  have hk_ae : ∀ i, AEStronglyMeasurable (fun ω => (matSqrt D *ᵥ ξ k ω) i) μ :=
    fun i => (hk_int i).aestronglyMeasurable
  exact integrable_dot_of_e2 (hξ2_int j) (hξ2_int k) hj_ae hk_ae

lemma integral_whitened_noise_cross_zero (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {ξ : ℕ → Ω → Fin n → ℝ} {j k : ℕ} (hjk : j < k)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ) :
    ∫ ω, ((matSqrt D *ᵥ ξ j ω) ⬝ᵥ (matSqrt D *ᵥ ξ k ω)) ∂μ = 0 := by
  have hj_sm_Fk : ∀ i, StronglyMeasurable[F k]
      (fun ω => (matSqrt D *ᵥ ξ j ω) i) := by
    intro i
    have h1 : StronglyMeasurable[F (j + 1)]
        (fun ω => (matSqrt D *ᵥ ξ j ω) i) :=
      stronglyMeasurable_coord_mulVec (m' := F (j + 1)) (A := matSqrt D)
        (f := ξ j) (hξ_sm j) i
    exact h1.mono (F.mono (by omega))
  have hk_int := whitened_noise_coord_integrable (μ := μ) F (hξ_sm k) (hξ2_int k)
  have hk_ae : ∀ i, AEStronglyMeasurable (fun ω => (matSqrt D *ᵥ ξ k ω) i) μ :=
    fun i => (hk_int i).aestronglyMeasurable
  have hj_amb_sm : ∀ i, StronglyMeasurable[mΩ]
      (fun ω => (matSqrt D *ᵥ ξ j ω) i) :=
    fun i => (hj_sm_Fk i).mono (F.le k)
  have hj_ae : ∀ i, AEStronglyMeasurable (fun ω => (matSqrt D *ᵥ ξ j ω) i) μ :=
    fun i => (hj_amb_sm i).aestronglyMeasurable
  have hprod_int : ∀ i, Integrable
      (fun ω => (matSqrt D *ᵥ ξ j ω) i * (matSqrt D *ᵥ ξ k ω) i) μ :=
    fun i => integrable_coord_mul_of_e2 (hξ2_int j) (hξ2_int k) hj_ae hk_ae i
  have hmean_k := whitened_noise_condExp_coord_zero (μ := μ) F hD
    (hξ_sm k) (hξ_mean k) (hξ2_int k)
  have hcond_zero : μ[fun ω => (matSqrt D *ᵥ ξ j ω) ⬝ᵥ (matSqrt D *ᵥ ξ k ω)
      | F k] =ᵐ[μ] 0 :=
    condExp_dot_eq_zero (μ := μ) (a := fun ω => matSqrt D *ᵥ ξ j ω)
      (b := fun ω => matSqrt D *ᵥ ξ k ω) (m := F k)
      hj_sm_Fk hk_int hprod_int hmean_k
  have hdot_int := integrable_dot_whitened_noise (μ := μ) F hξ_sm hξ2_int (j := j) (k := k)
  exact integral_eq_zero_of_condExp_zero (F.le k) hdot_int hcond_zero

lemma integral_e2_sum_whitened_noise_le (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {ξ : ℕ → Ω → Fin n → ℝ} {σξ : ℝ}
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => normD D (ξ t ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ)
    (t : ℕ) :
    (∫ ω, e2 (∑ j ∈ Finset.range t, matSqrt D *ᵥ ξ j ω) ∂μ) ≤
      (t : ℝ) * σξ ^ 2 := by
  let v : ℕ → Ω → Fin n → ℝ := fun j ω => matSqrt D *ᵥ ξ j ω
  have hfun : (fun ω => e2 (∑ j ∈ Finset.range t, matSqrt D *ᵥ ξ j ω)) =
      fun ω => (∑ j ∈ Finset.range t, e2 (v j ω)) +
        2 * ∑ j ∈ Finset.range t,
          ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) := by
    funext ω
    exact e2_sum_range (fun j => matSqrt D *ᵥ ξ j ω) t
  have hsum1_int : Integrable (fun ω => ∑ j ∈ Finset.range t, e2 (v j ω)) μ := by
    have h := integrable_finsetSum (s := Finset.range t)
      (f := fun j ω => e2 (v j ω)) (μ := μ)
      (fun j _ => hξ2_int j)
    simpa only [Finset.sum_apply] using h
  have hcross_int : ∀ j k : ℕ, Integrable (fun ω => v k ω ⬝ᵥ v j ω) μ := by
    intro j k
    simpa [v] using integrable_dot_whitened_noise (μ := μ) F hξ_sm hξ2_int (j := k) (k := j)
  have hinner_int : ∀ j : ℕ, Integrable
      (fun ω => ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) μ := by
    intro j
    have h := integrable_finsetSum (s := Finset.range j)
      (f := fun k ω => v k ω ⬝ᵥ v j ω) (μ := μ)
      (fun k _ => hcross_int j k)
    simpa only [Finset.sum_apply] using h
  have hdouble_int : Integrable
      (fun ω => ∑ j ∈ Finset.range t,
        ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) μ := by
    have h := integrable_finsetSum (s := Finset.range t)
      (f := fun j ω => ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) (μ := μ)
      (fun j _ => hinner_int j)
    simpa only [Finset.sum_apply] using h
  have hrhs_int : Integrable (fun ω => (∑ j ∈ Finset.range t, e2 (v j ω)) +
      2 * ∑ j ∈ Finset.range t,
        ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) μ :=
    hsum1_int.add (hdouble_int.const_mul 2)
  rw [hfun]
  have hint_split : (∫ ω, (∑ j ∈ Finset.range t, e2 (v j ω)) +
        2 * ∑ j ∈ Finset.range t,
          ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) ∂μ) =
      (∫ ω, ∑ j ∈ Finset.range t, e2 (v j ω) ∂μ) +
        2 * (∫ ω, ∑ j ∈ Finset.range t,
          ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) ∂μ) := by
    calc (∫ ω, (∑ j ∈ Finset.range t, e2 (v j ω)) +
          2 * ∑ j ∈ Finset.range t,
            ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) ∂μ)
        = (∫ ω, ∑ j ∈ Finset.range t, e2 (v j ω) ∂μ) +
            ∫ ω, 2 * (∑ j ∈ Finset.range t,
              ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) ∂μ := by
          have h := integral_add hsum1_int (hdouble_int.const_mul 2)
          simpa only [Pi.add_apply] using h
      _ = (∫ ω, ∑ j ∈ Finset.range t, e2 (v j ω) ∂μ) +
            2 * (∫ ω, ∑ j ∈ Finset.range t,
              ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) ∂μ) := by
          rw [integral_const_mul]
  rw [hint_split]
  have hsum1_eval : (∫ ω, ∑ j ∈ Finset.range t, e2 (v j ω) ∂μ) =
      ∑ j ∈ Finset.range t, (∫ ω, e2 (v j ω) ∂μ) :=
    integral_finsetSum (s := Finset.range t) (f := fun j ω => e2 (v j ω)) (μ := μ)
      (fun j _ => hξ2_int j)
  rw [hsum1_eval]
  have hdouble_zero : (∫ ω, ∑ j ∈ Finset.range t,
        ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) ∂μ) = 0 := by
    rw [integral_finsetSum (s := Finset.range t)
      (f := fun j ω => ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) (μ := μ)
      (fun j _ => hinner_int j)]
    apply Finset.sum_eq_zero
    intro j hj
    rw [integral_finsetSum (s := Finset.range j)
      (f := fun k ω => v k ω ⬝ᵥ v j ω) (μ := μ)
      (fun k _ => hcross_int j k)]
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k < j := Finset.mem_range.mp hk
    exact integral_whitened_noise_cross_zero (μ := μ) F hD hkj
      hξ_sm hξ_mean hξ2_int
  rw [hdouble_zero, mul_zero, add_zero]
  have hle : ∀ j ∈ Finset.range t,
      (∫ ω, e2 (v j ω) ∂μ) ≤ σξ ^ 2 := by
    intro j hj
    exact integral_whitened_e2_le_sigma (μ := μ) F hD (hξ_mom j) (hξ2_int j)
  have hsum_le := Finset.sum_le_sum hle
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum_le

end AccumNoise

section AccumNoise2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma integral_enorm_le_sqrt_integral_e2 {n : ℕ}
    {S : Ω → Fin n → ℝ}
    (hS_sm : ∀ i, StronglyMeasurable[mΩ] (fun ω => S ω i))
    (hS2_int : Integrable (fun ω => e2 (S ω)) μ) :
    (∫ ω, enorm (S ω) ∂μ) ≤ Real.sqrt (∫ ω, e2 (S ω) ∂μ) := by
  have hen_sm : StronglyMeasurable[mΩ] (fun ω => enorm (S ω)) :=
    stronglyMeasurable_enorm hS_sm
  have hen_sq_int : Integrable (fun ω => (enorm (S ω)) ^ 2) μ := by
    refine hS2_int.congr ?_
    filter_upwards with ω
    exact (enorm_sq (S ω)).symm
  have hen_int : Integrable (fun ω => enorm (S ω)) μ :=
    integrable_of_sq_integrable hen_sm.aestronglyMeasurable hen_sq_int
  have hjensen := sq_integral_le_integral_sq hen_int hen_sq_int
  have hnonneg : 0 ≤ (∫ ω, enorm (S ω) ∂μ) :=
    integral_nonneg (fun ω => enorm_nonneg (S ω))
  have hsq_int_eq : (∫ ω, (enorm (S ω)) ^ 2 ∂μ) =
      ∫ ω, e2 (S ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    exact enorm_sq (S ω)
  rw [hsq_int_eq] at hjensen
  have hsqrt := Real.sqrt_le_sqrt hjensen
  rwa [Real.sqrt_sq hnonneg] at hsqrt

lemma integrable_e2_sum_whitened_noise (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Ω → Fin n → ℝ}
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ)
    (t : ℕ) :
    Integrable (fun ω => e2 (∑ j ∈ Finset.range t, matSqrt D *ᵥ ξ j ω)) μ := by
  let v : ℕ → Ω → Fin n → ℝ := fun j ω => matSqrt D *ᵥ ξ j ω
  have hfun : (fun ω => e2 (∑ j ∈ Finset.range t, matSqrt D *ᵥ ξ j ω)) =
      fun ω => (∑ j ∈ Finset.range t, e2 (v j ω)) +
        2 * ∑ j ∈ Finset.range t,
          ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω) := by
    funext ω
    exact e2_sum_range (fun j => matSqrt D *ᵥ ξ j ω) t
  have hsum1_int : Integrable (fun ω => ∑ j ∈ Finset.range t, e2 (v j ω)) μ := by
    have h := integrable_finsetSum (s := Finset.range t)
      (f := fun j ω => e2 (v j ω)) (μ := μ)
      (fun j _ => hξ2_int j)
    simpa only [Finset.sum_apply] using h
  have hcross_int : ∀ j k : ℕ, Integrable (fun ω => v k ω ⬝ᵥ v j ω) μ := by
    intro j k
    simpa [v] using integrable_dot_whitened_noise (μ := μ) F hξ_sm hξ2_int (j := k) (k := j)
  have hinner_int : ∀ j : ℕ, Integrable
      (fun ω => ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) μ := by
    intro j
    have h := integrable_finsetSum (s := Finset.range j)
      (f := fun k ω => v k ω ⬝ᵥ v j ω) (μ := μ)
      (fun k _ => hcross_int j k)
    simpa only [Finset.sum_apply] using h
  have hdouble_int : Integrable
      (fun ω => ∑ j ∈ Finset.range t,
        ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) μ := by
    have h := integrable_finsetSum (s := Finset.range t)
      (f := fun j ω => ∑ k ∈ Finset.range j, (v k ω ⬝ᵥ v j ω)) (μ := μ)
      (fun j _ => hinner_int j)
    simpa only [Finset.sum_apply] using h
  rw [hfun]
  exact hsum1_int.add (hdouble_int.const_mul 2)

lemma stronglyMeasurable_sum_whitened_noise (F : Filtration ℕ mΩ)
    {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {ξ : ℕ → Ω → Fin n → ℝ} {t : ℕ}
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i)) :
    ∀ i, StronglyMeasurable[mΩ]
      (fun ω => (∑ j ∈ Finset.range t, matSqrt D *ᵥ ξ j ω) i) := by
  intro i
  have hsum : StronglyMeasurable[mΩ]
      (fun ω => ∑ j ∈ Finset.range t, (matSqrt D *ᵥ ξ j ω) i) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    have hle : F (j + 1) ≤ mΩ :=
      (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans (F.le t)
    exact (stronglyMeasurable_coord_mulVec (m' := F (j + 1)) (A := matSqrt D)
      (f := ξ j) (hξ_sm j) i).mono hle
  simpa [Finset.sum_apply] using hsum

end AccumNoise2

section DriftAccum
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem II.6.2: quadratic drift under accumulated-projection persistence. -/
theorem quadratic_drift_accumulated_projection
    (F : Filtration ℕ mΩ)
    {m n : ℕ} [NeZero n] {δ : Matrix (Fin m) (Fin n) ℝ}
    {Sig : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin m → ℝ) (hSig : Sig.PosDef) (hD : D.PosDef)
    {η γmax γ0 κ σξ : ℝ}
    (hη0 : 0 < η) (hγmax : 0 ≤ γmax) (hγ0 : 0 < γ0) (hκ : 0 < κ)
    (hσξ : 0 ≤ σξ)
    {x s ξ : ℕ → Ω → Fin n → ℝ} {γ : ℕ → Ω → ℝ}
    (hrec : ∀ t ω, x (t + 1) ω = x t ω -
      η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ x t ω - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
      (η * γ t ω) • s t ω + ξ t ω)
    (hx_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => x t ω i))
    (hs_sm : ∀ t i, StronglyMeasurable[F t] (fun ω => s t ω i))
    (hγ_sm : ∀ t, StronglyMeasurable[F t] (fun ω => γ t ω))
    (hctrl : ∀ t, ∀ᵐ ω ∂μ,
      normD D (s t ω) ≤ 1 ∧ |γ t ω| ≤ γmax)
    (hξ_sm : ∀ t i, StronglyMeasurable[F (t + 1)] (fun ω => ξ t ω i))
    (hξ_mean : ∀ t i, μ[fun ω => ξ t ω i | F t] =ᵐ[μ] 0)
    (hξ_mom : ∀ t, μ[fun ω => normD D (ξ t ω) ^ 2 | F t] ≤ᵐ[μ] fun _ => σξ ^ 2)
    (hξ2_int : ∀ t, Integrable (fun ω => e2 (matSqrt D *ᵥ ξ t ω)) μ)
    (hdisp_int : ∀ t, Integrable
      (fun ω => e2 (matSqrt D *ᵥ (x t ω - x 0 ω))) μ)
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hP_nonexp : ∀ z, enorm (P *ᵥ z) ≤ enorm z)
    (hP_range : ∀ z, P *ᵥ (LbarMat δ Sig D *ᵥ z) = 0)
    (hP_beta : P *ᵥ betaVec δ Sig D c = 0)
    (haccum : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      κ * (η * γ0 * (t : ℝ)) ≤
        enorm (∑ j ∈ Finset.range t,
          (η * γ j ω) • (P *ᵥ (matSqrt D *ᵥ s j ω)))) :
    ∀ t : ℕ, ∫ ω, e2 (matSqrt D *ᵥ (x t ω - x 0 ω)) ∂μ ≥
      (max 0 (κ * (η * γ0 * (t : ℝ)) - σξ * Real.sqrt (t : ℝ))) ^ 2 := by
  classical
  let y : ℕ → Ω → Fin n → ℝ := fun t ω => matSqrt D *ᵥ x t ω
  let st : ℕ → Ω → Fin n → ℝ := fun t ω => matSqrt D *ᵥ s t ω
  let xt : ℕ → Ω → Fin n → ℝ := fun t ω => matSqrt D *ᵥ ξ t ω
  let At : ℕ → Ω → Fin n → ℝ := fun t ω =>
    ∑ j ∈ Finset.range t, (η * γ j ω) • (P *ᵥ st j ω)
  let Nt : ℕ → Ω → Fin n → ℝ := fun t ω =>
    ∑ j ∈ Finset.range t, P *ᵥ xt j ω
  let S : ℕ → Ω → Fin n → ℝ := fun t ω =>
    ∑ j ∈ Finset.range t, xt j ω
  have hwy : ∀ t ω, y (t + 1) ω =
      Mmat η (LbarMat δ Sig D) *ᵥ y t ω + η • betaVec δ Sig D c +
        (η * γ t ω) • st t ω + xt t ω := by
    intro t ω
    let xω : ℕ → Fin n → ℝ := fun u => x u ω
    let sω : ℕ → Fin n → ℝ := fun u => s u ω
    let ξω : ℕ → Fin n → ℝ := fun u => ξ u ω
    let γω : ℕ → ℝ := fun u => γ u ω
    have hrecω : ∀ u, xω (u + 1) = xω u -
        η • (D⁻¹ *ᵥ (Lmat δ Sig *ᵥ xω u - δᵀ *ᵥ (Sig⁻¹ *ᵥ c))) +
        (η * γω u) • sω u + ξω u := by
      intro u; simpa [xω, sω, ξω, γω] using hrec u ω
    have h := whitened_recursion_unpinned δ c hD (η := η)
      (x := xω) (s := sω) (ξ := ξω) (γ := γω) hrecω t
    simpa [xω, sω, ξω, γω, y, st, xt] using h
  have hinc : ∀ t ω, y (t + 1) ω - y t ω =
      (η * γ t ω) • st t ω + xt t ω -
        η • (LbarMat δ Sig D *ᵥ y t ω) + η • betaVec δ Sig D c := by
    intro t ω
    have h := hwy t ω
    rw [Mmat_mulVec_eq] at h
    rw [h]
    abel
  have hPinc : ∀ t ω, P *ᵥ (y (t + 1) ω - y t ω) =
      (η * γ t ω) • (P *ᵥ st t ω) + P *ᵥ xt t ω := by
    intro t ω
    rw [hinc t ω]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hP_range, hP_beta, smul_zero, sub_zero, zero_add, add_zero]
  have hPtel : ∀ t ω, P *ᵥ (y t ω - y 0 ω) = At t ω + Nt t ω := by
    intro t
    induction t with
    | zero =>
      intro ω
      simp [At, Nt]
    | succ t ih =>
      intro ω
      have hsplit : y (t + 1) ω - y 0 ω =
          (y (t + 1) ω - y t ω) + (y t ω - y 0 ω) := by abel
      rw [hsplit, Matrix.mulVec_add, hPinc t ω, ih ω]
      have hAt : At (t + 1) ω = At t ω + (η * γ t ω) • (P *ᵥ st t ω) := by
        simp [At, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
      have hNt : Nt (t + 1) ω = Nt t ω + P *ᵥ xt t ω := by
        simp [Nt, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
      rw [hAt, hNt]
      abel
  have hN_eq : ∀ t ω, Nt t ω = P *ᵥ S t ω := by
    intro t ω
    simp [Nt, S, Matrix.mulVec_sum]
  have hpath : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      κ * (η * γ0 * (t : ℝ)) - enorm (Nt t ω) ≤
        enorm (matSqrt D *ᵥ (x t ω - x 0 ω)) := by
    intro t
    filter_upwards [haccum t] with ω hacc
    have hz_eq : matSqrt D *ᵥ (x t ω - x 0 ω) = y t ω - y 0 ω := by
      simp only [y]
      rw [Matrix.mulVec_sub]
    have h1 : enorm (P *ᵥ (y t ω - y 0 ω)) ≤ enorm (y t ω - y 0 ω) :=
      hP_nonexp (y t ω - y 0 ω)
    have h2 : P *ᵥ (y t ω - y 0 ω) = At t ω + Nt t ω := hPtel t ω
    rw [h2] at h1
    have h3 : enorm (At t ω) ≤ enorm (At t ω + Nt t ω) + enorm (Nt t ω) := by
      have h := enorm_add_le (At t ω + Nt t ω) (-(Nt t ω))
      have hEq : At t ω + Nt t ω + (-(Nt t ω)) = At t ω := by abel
      rw [hEq, enorm_neg] at h
      exact h
    have h4 : κ * (η * γ0 * (t : ℝ)) ≤ enorm (At t ω) := by
      simpa [At, st] using hacc
    rw [hz_eq]
    linarith [h1, h3, h4]
  have hS_sm : ∀ t i, StronglyMeasurable[mΩ] (fun ω => (S t ω) i) := by
    intro t i
    simpa [S, xt] using stronglyMeasurable_sum_whitened_noise
      F (D := D) (ξ := ξ) (t := t) hξ_sm i
  have hS2_int : ∀ t, Integrable (fun ω => e2 (S t ω)) μ := by
    intro t
    simpa [S, xt] using integrable_e2_sum_whitened_noise (μ := μ)
      F (D := D) (ξ := ξ) hξ_sm hξ2_int t
  have hS_bound : ∀ t : ℕ, (∫ ω, e2 (S t ω) ∂μ) ≤ (t : ℝ) * σξ ^ 2 := by
    intro t
    simpa [S, xt] using integral_e2_sum_whitened_noise_le (μ := μ)
      F hD hξ_sm hξ_mean hξ_mom hξ2_int t
  have hS_enorm_int : ∀ t, Integrable (fun ω => enorm (S t ω)) μ := by
    intro t
    have hsquare : Integrable (fun ω => (enorm (S t ω)) ^ 2) μ := by
      refine (hS2_int t).congr ?_
      filter_upwards with ω
      exact (enorm_sq (S t ω)).symm
    exact integrable_of_sq_integrable
      (stronglyMeasurable_enorm (m' := mΩ) (hS_sm t)).aestronglyMeasurable hsquare
  have hN_sm : ∀ t i, StronglyMeasurable[mΩ] (fun ω => (Nt t ω) i) := by
    intro t i
    have h := stronglyMeasurable_coord_mulVec (m' := mΩ) (A := P)
      (f := S t) (hS_sm t) i
    convert h using 1
    funext ω
    rw [hN_eq t ω]
  have hN_enorm_le : ∀ t ω, enorm (Nt t ω) ≤ enorm (S t ω) := by
    intro t ω
    rw [hN_eq t ω]
    exact hP_nonexp (S t ω)
  have hN_enorm_int : ∀ t, Integrable (fun ω => enorm (Nt t ω)) μ := by
    intro t
    have hmeas : AEStronglyMeasurable (fun ω => enorm (Nt t ω)) μ :=
      (stronglyMeasurable_enorm (m' := mΩ) (hN_sm t)).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂μ, ‖enorm (Nt t ω)‖ ≤ enorm (S t ω) := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (enorm_nonneg _)]
      exact hN_enorm_le t ω
    exact Integrable.mono' (hS_enorm_int t) hmeas hbound
  have hN_le : ∀ t : ℕ, (∫ ω, enorm (Nt t ω) ∂μ) ≤ σξ * Real.sqrt (t : ℝ) := by
    intro t
    have hmono : (∫ ω, enorm (Nt t ω) ∂μ) ≤ ∫ ω, enorm (S t ω) ∂μ :=
      integral_mono_ae (hN_enorm_int t) (hS_enorm_int t)
        (Filter.Eventually.of_forall (fun ω => hN_enorm_le t ω))
    have hS_sqrt : (∫ ω, enorm (S t ω) ∂μ) ≤
        Real.sqrt ((t : ℝ) * σξ ^ 2) := by
      have h1 := integral_enorm_le_sqrt_integral_e2 (μ := μ) (S := S t)
        (hS_sm t) (hS2_int t)
      exact h1.trans (Real.sqrt_le_sqrt (hS_bound t))
    have hsqrt_eq : Real.sqrt ((t : ℝ) * σξ ^ 2) = σξ * Real.sqrt (t : ℝ) := by
      rw [mul_comm]
      rw [Real.sqrt_mul (sq_nonneg σξ)]
      rw [Real.sqrt_sq hσξ]
    rw [hsqrt_eq] at hS_sqrt
    linarith
  intro t
  let z : Ω → Fin n → ℝ := fun ω => matSqrt D *ᵥ (x t ω - x 0 ω)
  have hz_sm : ∀ i, StronglyMeasurable[mΩ] (fun ω => z ω i) := by
    intro i
    apply stronglyMeasurable_coord_mulVec (m' := mΩ) (A := matSqrt D)
      (f := fun ω => x t ω - x 0 ω)
    intro j
    have hxt : StronglyMeasurable[mΩ] (fun ω => x t ω j) :=
      (hx_sm t j).mono (F.le t)
    have hx0 : StronglyMeasurable[mΩ] (fun ω => x 0 ω j) :=
      (hx_sm 0 j).mono (F.le 0)
    have hsub : (fun ω : Ω => (x t ω - x 0 ω) j) =
        (fun ω => x t ω j) - (fun ω => x 0 ω j) := by
      funext ω; rfl
    rw [hsub]
    exact hxt.sub hx0
  have hz_sq_int : Integrable (fun ω => (enorm (z ω)) ^ 2) μ := by
    refine (hdisp_int t).congr ?_
    filter_upwards with ω
    exact (enorm_sq (z ω)).symm
  have hz_en_int : Integrable (fun ω => enorm (z ω)) μ :=
    integrable_of_sq_integrable
      (stronglyMeasurable_enorm (m' := mΩ) hz_sm).aestronglyMeasurable hz_sq_int
  have hconst_int : Integrable (fun _ : Ω => κ * (η * γ0 * (t : ℝ))) μ :=
    integrable_const _
  have hdiff_int : Integrable
      (fun ω => κ * (η * γ0 * (t : ℝ)) - enorm (Nt t ω)) μ :=
    hconst_int.sub (hN_enorm_int t)
  have hpath_ae : ∀ᵐ ω ∂μ,
      κ * (η * γ0 * (t : ℝ)) - enorm (Nt t ω) ≤ enorm (z ω) := by
    filter_upwards [hpath t] with ω hω
    simpa [z] using hω
  have hint_lower : (∫ ω, (κ * (η * γ0 * (t : ℝ)) - enorm (Nt t ω)) ∂μ) ≤
      ∫ ω, enorm (z ω) ∂μ :=
    integral_mono_ae hdiff_int hz_en_int hpath_ae
  have heval_lower : (∫ ω, (κ * (η * γ0 * (t : ℝ)) - enorm (Nt t ω)) ∂μ) =
      κ * (η * γ0 * (t : ℝ)) - ∫ ω, enorm (Nt t ω) ∂μ := by
    have h1 : (∫ ω, (κ * (η * γ0 * (t : ℝ)) - enorm (Nt t ω)) ∂μ) =
        (∫ _ : Ω, κ * (η * γ0 * (t : ℝ)) ∂μ) - ∫ ω, enorm (Nt t ω) ∂μ := by
      have := integral_sub hconst_int (hN_enorm_int t)
      simpa only [Pi.sub_apply] using this
    rw [h1, integral_const, probReal_univ, one_smul]
  have hR_le : κ * (η * γ0 * (t : ℝ)) - σξ * Real.sqrt (t : ℝ) ≤
      ∫ ω, enorm (z ω) ∂μ := by
    linarith [hint_lower, hN_le t, heval_lower]
  have hint_nonneg : 0 ≤ ∫ ω, enorm (z ω) ∂μ :=
    integral_nonneg (fun ω => enorm_nonneg (z ω))
  have hmax_le : max 0 (κ * (η * γ0 * (t : ℝ)) - σξ * Real.sqrt (t : ℝ)) ≤
      ∫ ω, enorm (z ω) ∂μ := max_le hint_nonneg hR_le
  have hmax_nonneg : 0 ≤ max 0 (κ * (η * γ0 * (t : ℝ)) -
      σξ * Real.sqrt (t : ℝ)) := le_max_left _ _
  have hsq_le : (max 0 (κ * (η * γ0 * (t : ℝ)) -
        σξ * Real.sqrt (t : ℝ))) ^ 2 ≤
      (∫ ω, enorm (z ω) ∂μ) ^ 2 :=
    pow_le_pow_left₀ hmax_nonneg hmax_le 2
  have hjensen : (∫ ω, enorm (z ω) ∂μ) ^ 2 ≤ ∫ ω, e2 (z ω) ∂μ := by
    have h := sq_integral_le_integral_sq hz_en_int hz_sq_int
    have hEq : (∫ ω, (enorm (z ω)) ^ 2 ∂μ) = ∫ ω, e2 (z ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      exact enorm_sq (z ω)
    rwa [hEq] at h
  have hfinal : (max 0 (κ * (η * γ0 * (t : ℝ)) -
        σξ * Real.sqrt (t : ℝ))) ^ 2 ≤
      ∫ ω, e2 (matSqrt D *ᵥ (x t ω - x 0 ω)) ∂μ := by
    have hle := hsq_le.trans hjensen
    simpa [z] using hle
  simpa [ge_iff_le] using hfinal

end DriftAccum

end LeanProofs.Prop2
