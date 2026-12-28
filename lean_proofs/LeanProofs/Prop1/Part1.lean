import Mathlib
import Mathlib.Analysis.Convolution
import LeanProofs.Prop1.Projector

/-! # Proposition 1, Part 1: isometric factorization and Gaussian MGF

This file contains

* the spectral construction of an isometric factor `U : Matrix (Fin (m+n)) (Fin m) ℝ`
  with `Uᵀ * U = 1` and `U * Uᵀ = Π_⊥`;
* the deterministic identity `T_{H^1} = ‖m + ξ‖₂²` for `ξ = Uᵀ ζ`;
* the exact scalar and vector MGF computations for (noncentral) chi-square laws.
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

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Real
open LeanProofs.Theorem1


namespace LeanProofs.Prop1

noncomputable section

variable {m n : ℕ}

/-! ### Hermitian idempotent matrix factorization -/

lemma PiPerp_isHermitian (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    (PiPerp Sig δ).IsHermitian := by
  have h := PiPerp_transpose Sig δ hSig hδ
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The spectral decomposition of `Π_⊥` written entrywise. -/
lemma PiPerp_spectral_entries (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (i j : Fin (m + n)) :
    let hP := PiPerp_isHermitian Sig δ hSig hδ
    let O : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    (hP.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    PiPerp Sig δ i j = ∑ k, O i k * hP.eigenvalues k * O j k := by
  intro hP O
  have hspec : PiPerp Sig δ
      = O * diagonal (fun k => hP.eigenvalues k) * Oᵀ := by
    have h := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hstar : star (↑hP.eigenvectorUnitary :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = Oᵀ := by
      ext a b
      simp [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hdiag : (RCLike.ofReal ∘ hP.eigenvalues :
        Fin (m + n) → ℝ) = hP.eigenvalues := by
      ext k
      simp
    simpa [O, hstar, hdiag] using h
  have hentry := congrArg (fun M => M i j) hspec
  rw [hentry, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [Matrix.diagonal_apply, Matrix.transpose_apply]
  · intro b _ hbk
    simp [Matrix.diagonal_apply, hbk]
  · intro hk
    simp at hk

lemma eigenvector_ne_zero {Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ}
    {δ : Matrix (Fin (m + n)) (Fin n) ℝ}
    (hP : (PiPerp Sig δ).IsHermitian) (k : Fin (m + n)) :
    ⇑(hP.eigenvectorBasis k) ≠ (0 : Fin (m + n) → ℝ) := by
  intro h0
  have hnorm : ‖hP.eigenvectorBasis k‖ = 1 :=
    hP.eigenvectorBasis.orthonormal.norm_eq_one k
  have h0' : hP.eigenvectorBasis k = 0 := by
    ext i
    exact congrFun h0 i
  rw [h0', norm_zero] at hnorm
  norm_num at hnorm

lemma PiPerp_eigenvalues_sq_eq (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    let hP := PiPerp_isHermitian Sig δ hSig hδ
    ∀ k, (hP.eigenvalues k) ^ 2 = hP.eigenvalues k := by
  intro hP k
  set v := ⇑(hP.eigenvectorBasis k)
  have hv : v ≠ 0 := eigenvector_ne_zero hP k
  have heig : PiPerp Sig δ *ᵥ v = (hP.eigenvalues k) • v := hP.mulVec_eigenvectorBasis k
  have hidem : PiPerp Sig δ *ᵥ (PiPerp Sig δ *ᵥ v) = PiPerp Sig δ *ᵥ v := by
    rw [Matrix.mulVec_mulVec, PiPerp_mul_self Sig δ hSig hδ]
  have hsmul : (hP.eigenvalues k * hP.eigenvalues k) • v = (hP.eigenvalues k) • v := by
    calc
      (hP.eigenvalues k * hP.eigenvalues k) • v
          = hP.eigenvalues k • (hP.eigenvalues k • v) := by rw [smul_smul]
      _ = hP.eigenvalues k • (PiPerp Sig δ *ᵥ v) := by rw [heig]
      _ = PiPerp Sig δ *ᵥ (hP.eigenvalues k • v) := by rw [Matrix.mulVec_smul]
      _ = PiPerp Sig δ *ᵥ (PiPerp Sig δ *ᵥ v) := by rw [heig]
      _ = PiPerp Sig δ *ᵥ v := hidem
      _ = hP.eigenvalues k • v := heig
  have hsub : ((hP.eigenvalues k) ^ 2 - hP.eigenvalues k) • v = 0 := by
    rw [sub_smul, sq]
    rw [hsmul, sub_self]
  have hzero := (smul_eq_zero.mp hsub).resolve_right hv
  nlinarith

lemma PiPerp_eigenvalues_zero_or_one (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    let hP := PiPerp_isHermitian Sig δ hSig hδ
    ∀ k, hP.eigenvalues k = 0 ∨ hP.eigenvalues k = 1 := by
  intro hP k
  have h := PiPerp_eigenvalues_sq_eq Sig δ hSig hδ k
  have hfact : hP.eigenvalues k * (hP.eigenvalues k - 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfact with h0 | h1
  · exact Or.inl h0
  · right; linarith

lemma trace_eq_sum_eigenvalues (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    let hP := PiPerp_isHermitian Sig δ hSig hδ
    Matrix.trace (PiPerp Sig δ) = ∑ k, hP.eigenvalues k := by
  intro hP
  set O : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    (hP.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
  have hspec : PiPerp Sig δ
      = O * diagonal (fun k => hP.eigenvalues k) * Oᵀ := by
    have h := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hstar : star (↑hP.eigenvectorUnitary :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = Oᵀ := by
      ext a b
      simp [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hdiag : (RCLike.ofReal ∘ hP.eigenvalues :
        Fin (m + n) → ℝ) = hP.eigenvalues := by
      ext k
      simp
    simpa [O, hstar, hdiag] using h
  have hOtO : Oᵀ * O = 1 := by
    have h := Unitary.coe_star_mul_self hP.eigenvectorUnitary
    change star O * O = 1 at h
    simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc
    Matrix.trace (PiPerp Sig δ)
        = Matrix.trace (O * diagonal (fun k => hP.eigenvalues k) * Oᵀ) :=
          congrArg Matrix.trace hspec
    _ = Matrix.trace (Oᵀ * (O * diagonal (fun k => hP.eigenvalues k))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Oᵀ * O) * diagonal (fun k => hP.eigenvalues k)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (1 * diagonal (fun k => hP.eigenvalues k)) := by rw [hOtO]
    _ = Matrix.trace (diagonal (fun k => hP.eigenvalues k)) := by rw [Matrix.one_mul]
    _ = ∑ k, hP.eigenvalues k := Matrix.trace_diagonal _

lemma card_eigenvalues_one (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    let hP := PiPerp_isHermitian Sig δ hSig hδ
    Fintype.card {k : Fin (m + n) // hP.eigenvalues k = 1} = m := by
  intro hP
  have htr := trace_PiPerp Sig δ hSig hδ
  have hsum := trace_eq_sum_eigenvalues Sig δ hSig hδ
  have hsum' : (∑ k, hP.eigenvalues k) = ∑ k, (if hP.eigenvalues k = 1 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases PiPerp_eigenvalues_zero_or_one Sig δ hSig hδ k with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum_nat : (∑ k, (if hP.eigenvalues k = 1 then (1 : ℝ) else 0))
      = ((Fintype.card {k : Fin (m + n) // hP.eigenvalues k = 1} : ℕ) : ℝ) := by
    rw [Fintype.card_subtype]
    have hb := Finset.sum_boole (R := ℝ)
      (fun k : Fin (m + n) => hP.eigenvalues k = 1) (Finset.univ : Finset (Fin (m + n)))
    simpa using hb.symm
  have hreal : (m : ℝ) = (Fintype.card {k : Fin (m + n) // hP.eigenvalues k = 1} : ℝ) := by
    rw [← htr, hsum, hsum', hsum_nat]
  exact_mod_cast hreal.symm

/-- Every Hermitian idempotent matrix of trace `m` factors as `U Uᵀ` with `Uᵀ U = 1`. -/
theorem exists_isometric_factor (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) :
    ∃ U : Matrix (Fin (m + n)) (Fin m) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = PiPerp Sig δ := by
  classical
  let hP := PiPerp_isHermitian Sig δ hSig hδ
  let O : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    (hP.eigenvectorUnitary : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
  let ones := {k : Fin (m + n) // hP.eigenvalues k = 1}
  have hcard : Fintype.card ones = m := card_eigenvalues_one Sig δ hSig hδ
  let φ : Fin m ≃ ones := ((Fintype.equivFin ones).trans (finCongr hcard)).symm
  let U : Matrix (Fin (m + n)) (Fin m) ℝ := fun i j => O i (φ j).val
  refine ⟨U, ?_, ?_⟩
  · have hOtO : Oᵀ * O = 1 := by
      have h := Unitary.coe_star_mul_self hP.eigenvectorUnitary
      change star O * O = 1 at h
      simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    ext i j
    have hcalc : (Uᵀ * U) i j
        = ∑ k : Fin (m + n), O k (φ i).val * O k (φ j).val := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change U k i * U k j = O k (φ i).val * O k (φ j).val
      rfl
    rw [hcalc]
    have h1 : (Oᵀ * O) (φ i).val (φ j).val
        = ∑ k : Fin (m + n), O k (φ i).val * O k (φ j).val := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← h1, hOtO]
    simp only [Matrix.one_apply]
    have hiff : (φ i).val = (φ j).val ↔ i = j := by
      constructor
      · intro h
        have : φ i = φ j := Subtype.ext h
        exact φ.injective this
      · intro h; rw [h]
    simp [hiff, Matrix.one_apply]
  · have hspec_entries := PiPerp_spectral_entries Sig δ hSig hδ
    ext i j
    have hPentry := hspec_entries i j
    have hsum_split : (∑ k : Fin (m + n), O i k * hP.eigenvalues k * O j k)
        = ∑ k ∈ Finset.univ.filter (fun k => hP.eigenvalues k = 1),
            O i k * O j k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · simp [hk]
      · have h0 : hP.eigenvalues k = 0 := by
          rcases PiPerp_eigenvalues_zero_or_one Sig δ hSig hδ k with h0 | h1
          · exact h0
          · exact absurd h1 hk
        simp [h0]
    have hreindex : (∑ k ∈ Finset.univ.filter (fun k => hP.eigenvalues k = 1),
          O i k * O j k)
        = ∑ l : Fin m, O i (φ l).val * O j (φ l).val := by
      have hfilt : Finset.univ.filter (fun k => hP.eigenvalues k = 1)
          = Finset.univ.image (fun l : Fin m => (φ l).val) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk
          let kk : ones := ⟨k, hk⟩
          refine ⟨φ.symm kk, ?_⟩
          simp [kk]
        · rintro ⟨l, rfl⟩
          exact (φ l).property
      rw [hfilt]
      have hinj : Function.Injective (fun l : Fin m => (φ l).val) := by
        intro a b h
        exact φ.injective (Subtype.ext h)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have hmul : (U * Uᵀ) i j = ∑ l : Fin m, O i (φ l).val * O j (φ l).val := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      change U i l * U j l = O i (φ l).val * O j (φ l).val
      rfl
    rw [hmul, ← hreindex, ← hsum_split, ← hPentry]

/-! ### Deterministic reduction to a sum of squares -/

lemma dotProduct_mulVec_transpose_rect {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ)
    (v : Fin q → ℝ) (w : Fin d → ℝ) :
    (U *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Uᵀ *ᵥ w) := by
  calc
    (U *ᵥ v) ⬝ᵥ w = w ⬝ᵥ (U *ᵥ v) := dotProduct_comm _ _
    _ = (w ᵥ* U) ⬝ᵥ v := by rw [dotProduct_mulVec]
    _ = (Uᵀ *ᵥ w) ⬝ᵥ v := by
      have h := vecMul_transpose Uᵀ w
      simp only [transpose_transpose] at h
      rw [h]
    _ = v ⬝ᵥ (Uᵀ *ᵥ w) := dotProduct_comm _ _

lemma normSq_mulVec_of_orthonormal_cols {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ)
    (hU : Uᵀ * U = 1) (v : Fin q → ℝ) :
    normSq (U *ᵥ v) = normSq v := by
  unfold normSq
  calc
    (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ v)) :=
      dotProduct_mulVec_transpose_rect U v (U *ᵥ v)
    _ = v ⬝ᵥ ((Uᵀ * U) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ (1 *ᵥ v) := by rw [hU]
    _ = v ⬝ᵥ v := by rw [Matrix.one_mulVec]

lemma TH1_eq_normSq_UT (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) (hPi : U * Uᵀ = PiPerp Sig δ)
    (c : Fin (m + n) → ℝ) :
    TH1 Sig δ c = normSq (Uᵀ *ᵥ (matInvSqrt Sig *ᵥ c)) := by
  rw [TH1_eq_normSq Sig δ hSig hδ]
  set z := matInvSqrt Sig *ᵥ c
  have hz : PiPerp Sig δ *ᵥ z = U *ᵥ (Uᵀ *ᵥ z) := by
    rw [← hPi]
    exact (Matrix.mulVec_mulVec (M := U) (N := Uᵀ) (v := z)).symm
  rw [hz, normSq_mulVec_of_orthonormal_cols U hU]

lemma UT_muPerp_eq_UT_ztrue (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) (hPi : U * Uᵀ = PiPerp Sig δ)
    (ctrue : Fin (m + n) → ℝ) :
    Uᵀ *ᵥ muPerp Sig δ ctrue = Uᵀ *ᵥ ztrue Sig ctrue := by
  have hmu : muPerp Sig δ ctrue = U *ᵥ (Uᵀ *ᵥ ztrue Sig ctrue) := by
    rw [← PiPerp_mulVec_ztrue Sig δ hSig ctrue, ← hPi]
    exact (Matrix.mulVec_mulVec (M := U) (N := Uᵀ) (v := ztrue Sig ctrue)).symm
  rw [hmu]
  rw [Matrix.mulVec_mulVec]
  rw [hU, Matrix.one_mulVec]

/-- The projected mean in the isometric factor coordinates `m = Uᵀ μ_⊥`. -/
def mSignal (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ)
    (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (ctrue : Fin (m + n) → ℝ) : Fin m → ℝ :=
  Uᵀ *ᵥ muPerp Sig δ ctrue

/-- The transformed noise coordinates `ξ = Uᵀ Σ^{-1/2} ε`. -/
def xiSignal (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (ε : Fin (m + n) → ℝ) : Fin m → ℝ :=
  Uᵀ *ᵥ (matInvSqrt Sig *ᵥ ε)

lemma TH1_eq_normSq_m_add_xi (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) (hPi : U * Uᵀ = PiPerp Sig δ)
    (ctrue ε : Fin (m + n) → ℝ) :
    TH1 Sig δ (ctrue + ε) = normSq (mSignal Sig δ U ctrue + xiSignal Sig U ε) := by
  rw [TH1_eq_normSq_UT Sig δ hSig hδ U hU hPi]
  have hsplit : Uᵀ *ᵥ (matInvSqrt Sig *ᵥ (ctrue + ε))
      = mSignal Sig δ U ctrue + xiSignal Sig U ε := by
    rw [Matrix.mulVec_add]
    simp only [mSignal, xiSignal]
    rw [Matrix.mulVec_add]
    congr 1
    exact (UT_muPerp_eq_UT_ztrue Sig δ hSig hδ U hU hPi ctrue).symm
  rw [hsplit]

lemma normSq_eq_sum_sq {q : ℕ} (v : Fin q → ℝ) :
    normSq v = ∑ i, (v i) ^ 2 := by
  simp [normSq, dotProduct, sq]

/-! ### Exact scalar and vector MGF computations -/

set_option maxHeartbeats 1000000 in
-- Gaussian normalization and completing-the-square algebra are elaboration-heavy.
/-- Exact MGF of a shifted squared standard Gaussian. -/
lemma integral_exp_mul_sq_gaussianReal (μ s : ℝ) (hs : s < 1 / 2) :
    ∫ x : ℝ, Real.exp (s * (μ + x) ^ 2) ∂(gaussianReal 0 1)
      = (Real.sqrt (1 - 2 * s))⁻¹ * Real.exp (s * μ ^ 2 / (1 - 2 * s)) := by
  set c := 1 - 2 * s with hc_def
  have hc : 0 < c := by linarith
  have hcne : c ≠ 0 := ne_of_gt hc
  set a := 2 * s * μ / c with ha_def
  set b := c / 2 with hb_def
  have hb : 0 < b := by positivity
  have hexp : ∀ x : ℝ, Real.exp (-x ^ 2 / 2 + s * (μ + x) ^ 2)
      = Real.exp (s * μ ^ 2 / c) * Real.exp (-b * (x - a) ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    have h2 : (1 - 2 * s) ≠ 0 := by linarith
    rw [hb_def, ha_def, hc_def]
    field_simp [h2]
    ring
  calc
    ∫ x : ℝ, Real.exp (s * (μ + x) ^ 2) ∂(gaussianReal 0 1)
        = ∫ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (s * (μ + x) ^ 2) :=
          integral_gaussianReal_eq_integral_smul (by norm_num)
    _ = ∫ x : ℝ, (Real.sqrt (2 * π))⁻¹ *
          (Real.exp (-x ^ 2 / 2) * Real.exp (s * (μ + x) ^ 2)) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [show gaussianPDFReal 0 1 x
              = (Real.sqrt (2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) by
            simp [gaussianPDFReal]]
          rw [smul_eq_mul]
          ring
    _ = (Real.sqrt (2 * π))⁻¹ *
          ∫ x : ℝ, (Real.exp (-x ^ 2 / 2) * Real.exp (s * (μ + x) ^ 2)) := by
          rw [integral_const_mul]
    _ = (Real.sqrt (2 * π))⁻¹ *
          ∫ x : ℝ, (Real.exp (s * μ ^ 2 / c) * Real.exp (-b * (x - a) ^ 2)) := by
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          rw [← Real.exp_add, hexp x]
    _ = (Real.sqrt (2 * π))⁻¹ *
          (Real.exp (s * μ ^ 2 / c) * ∫ x : ℝ, Real.exp (-b * (x - a) ^ 2)) := by
          rw [integral_const_mul]
    _ = (Real.sqrt (2 * π))⁻¹ *
          (Real.exp (s * μ ^ 2 / c) * ∫ y : ℝ, Real.exp (-b * y ^ 2)) := by
          rw [integral_sub_right_eq_self (f := fun y : ℝ => Real.exp (-b * y ^ 2)) a]
    _ = (Real.sqrt (2 * π))⁻¹ *
          (Real.exp (s * μ ^ 2 / c) * Real.sqrt (π / b)) := by
          rw [integral_gaussian b]
    _ = (Real.sqrt c)⁻¹ * Real.exp (s * μ ^ 2 / c) := by
          have hconst : (Real.sqrt (2 * π))⁻¹ * Real.sqrt (π / b) = (Real.sqrt c)⁻¹ := by
            rw [hb_def]
            have hpi : π / (c / 2) = (2 * π) / c := by field_simp
            rw [hpi, Real.sqrt_div (by positivity) c,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hsq : Real.sqrt (2 * π) ≠ 0 := by positivity
            field_simp
          rw [← hconst]
          ring

/-- Product measure of `q` i.i.d. standard Gaussian coordinates. -/
def stdNormalMeasure (q : ℕ) : Measure (Fin q → ℝ) :=
  Measure.pi (fun _ : Fin q => gaussianReal 0 1)

instance stdNormalMeasure_isProbability (q : ℕ) :
    IsProbabilityMeasure (stdNormalMeasure q) := by
  unfold stdNormalMeasure
  infer_instance

/-- The noncentral chi-square MGF with `q` degrees of freedom and noncentrality `lam`. -/
def noncentralChiSquareMGF (q : ℕ) (lam s : ℝ) : ℝ :=
  ((Real.sqrt (1 - 2 * s))⁻¹) ^ q * Real.exp (s * lam / (1 - 2 * s))

/-- Exact MGF of `∑_i (m_i + Z_i)^2` for `q` independent standard Gaussians. -/
theorem mgf_sum_sq_stdNormal (q : ℕ) (mvec : Fin q → ℝ) (s : ℝ) (hs : s < 1 / 2) :
    ∫ ω : Fin q → ℝ,
        Real.exp (s * ∑ i, (mvec i + ω i) ^ 2) ∂(stdNormalMeasure q)
      = noncentralChiSquareMGF q (∑ i, (mvec i) ^ 2) s := by
  let f : Fin q → ℝ → ℝ := fun i x => Real.exp (s * (mvec i + x) ^ 2)
  have hprod : ∀ ω : Fin q → ℝ,
      Real.exp (s * ∑ i, (mvec i + ω i) ^ 2) = ∏ i, f i (ω i) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum]
  calc
    ∫ ω : Fin q → ℝ,
        Real.exp (s * ∑ i, (mvec i + ω i) ^ 2) ∂(stdNormalMeasure q)
        = ∫ ω : Fin q → ℝ, ∏ i, f i (ω i) ∂(stdNormalMeasure q) := by
          apply integral_congr_ae
          filter_upwards with ω
          exact hprod ω
    _ = ∏ i, ∫ x : ℝ, f i x ∂(gaussianReal 0 1) := by
          unfold stdNormalMeasure
          exact integral_fintype_prod_eq_prod f
    _ = ∏ i, ((Real.sqrt (1 - 2 * s))⁻¹ *
          Real.exp (s * (mvec i) ^ 2 / (1 - 2 * s))) := by
          apply Finset.prod_congr rfl
          intro i _
          exact integral_exp_mul_sq_gaussianReal (mvec i) s hs
    _ = (∏ _i : Fin q, (Real.sqrt (1 - 2 * s))⁻¹) *
          ∏ i : Fin q, Real.exp (s * (mvec i) ^ 2 / (1 - 2 * s)) := by
          rw [Finset.prod_mul_distrib]
    _ = ((Real.sqrt (1 - 2 * s))⁻¹) ^ q *
          Real.exp (∑ i : Fin q, s * (mvec i) ^ 2 / (1 - 2 * s)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    _ = ((Real.sqrt (1 - 2 * s))⁻¹) ^ q *
          Real.exp (s * (∑ i : Fin q, (mvec i) ^ 2) / (1 - 2 * s)) := by
          congr 2
          rw [Finset.mul_sum, Finset.sum_div]
    _ = noncentralChiSquareMGF q (∑ i, (mvec i) ^ 2) s := rfl


/-- Transfer of the exact noncentral chi-square MGF to the observation model. -/
theorem part1_noncentral_chi_square_mgf
    (Sig : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (δ : Matrix (Fin (m + n)) (Fin n) ℝ) (hSig : Sig.PosDef)
    (hδ : FullColumnRank δ) (U : Matrix (Fin (m + n)) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) (hPi : U * Uᵀ = PiPerp Sig δ)
    (ctrue : Fin (m + n) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : Ω → (Fin (m + n) → ℝ))
    (hξ : HasLaw (fun ω => xiSignal Sig U (ε ω)) (stdNormalMeasure m) P)
    (s : ℝ) (hs : s < 1 / 2) :
    mgf (fun ω => TH1 Sig δ (ctrue + ε ω)) P s
      = noncentralChiSquareMGF m (normSq (mSignal Sig δ U ctrue)) s := by
  let Xfun : (Fin m → ℝ) → ℝ :=
    fun x => Real.exp (s * ∑ i, (mSignal Sig δ U ctrue i + x i) ^ 2)
  have hmeasX : AEStronglyMeasurable Xfun (stdNormalMeasure m) := by
    have hcont : Continuous Xfun := by
      unfold Xfun
      fun_prop
    exact hcont.aestronglyMeasurable
  have hmeasX' : AEStronglyMeasurable Xfun
      (P.map (fun ω => xiSignal Sig U (ε ω))) := by
    rw [hξ.map_eq]
    exact hmeasX
  have hstep1 : ∀ ω : Ω,
      Real.exp (s * TH1 Sig δ (ctrue + ε ω))
        = Xfun (xiSignal Sig U (ε ω)) := by
    intro ω
    rw [TH1_eq_normSq_m_add_xi Sig δ hSig hδ U hU hPi ctrue (ε ω)]
    unfold Xfun
    rw [normSq_eq_sum_sq]
    simp only [Pi.add_apply]
  calc
    mgf (fun ω => TH1 Sig δ (ctrue + ε ω)) P s
        = ∫ ω : Ω, Real.exp (s * TH1 Sig δ (ctrue + ε ω)) ∂P := rfl
    _ = ∫ ω : Ω, Xfun (xiSignal Sig U (ε ω)) ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          exact hstep1 ω
    _ = ∫ x : Fin m → ℝ, Xfun x
          ∂(P.map (fun ω => xiSignal Sig U (ε ω))) := by
          rw [integral_map hξ.aemeasurable hmeasX']
    _ = ∫ x : Fin m → ℝ, Xfun x ∂(stdNormalMeasure m) := by rw [hξ.map_eq]
    _ = ∫ x : Fin m → ℝ,
          Real.exp (s * ∑ i, (mSignal Sig δ U ctrue i + x i) ^ 2)
            ∂(stdNormalMeasure m) := rfl
    _ = noncentralChiSquareMGF m (∑ i, (mSignal Sig δ U ctrue i) ^ 2) s :=
          mgf_sum_sq_stdNormal m (mSignal Sig δ U ctrue) s hs
    _ = noncentralChiSquareMGF m (normSq (mSignal Sig δ U ctrue)) s := by
          rw [normSq_eq_sum_sq]


end

end LeanProofs.Prop1
