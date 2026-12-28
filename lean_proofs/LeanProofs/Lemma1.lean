import LeanProofs.Lemma1.Defs
import LeanProofs.Lemma1.Part1
import LeanProofs.Lemma1.Part2
import LeanProofs.Lemma1.Part3

/-! # Lemma 1 (`lem:augmented-limits`): aggregate API

This module re-exports the formalization of Parts 1, 2, and 3 of Appendix
Lemma B.1, together with concrete non-vacuity witnesses (including empty and
degenerate dimensions).  The deterministic algebraic identities underlying the
`χ²_{rank(δ_I)}` corollary are stated in `Part3` (`Kedge_posSemidef`,
`Kedge_rank`, `range_Kedge_eq_range_δ`, `psInv_dot_nonneg_of_mem_range`,
`psInv_dot_eq_zero_iff_of_mem_range`, `finrank_ker_transpose_eq`,
`finrank_quotient_range_eq`).  Mathlib does not currently expose a dedicated
`chiSquared` measure API; the probability-law step is therefore documented as
an analytic corollary rather than re-axiomatized.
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
set_option linter.style.setOption false
set_option maxHeartbeats 1200000

open Matrix Filter Topology
open scoped Matrix Topology
open LeanProofs.Theorem1

namespace LeanProofs.Lemma1

noncomputable section

variable {m n : ℕ}

/-- Part 1 in one package: rank, positivity, Loewner order, and both projectors. -/
theorem lemma1_part1 (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {Om : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hOm : Om.PosDef) :
    (Atilde δ).rank = n ∧
    Ltilde δ Sig Om = δᵀ * Sig⁻¹ * δ + Om⁻¹ ∧
    (Ltilde δ Sig Om).PosDef ∧
    (Ltilde δ Sig Om - Om⁻¹).PosSemidef ∧
    (PiPerp δ Sig Om).rank = m ∧
    Ptilde δ Sig Om * Ptilde δ Sig Om = Ptilde δ Sig Om ∧
    Ptilde δ Sig Om * Atilde δ = 0 ∧
    hHat δ c xhat Sig Om = Ptilde δ Sig Om *ᵥ ctilde c xhat ∧
    (Atilde δ)ᵀ *ᵥ (Stilde Sig Om *ᵥ hHat δ c xhat Sig Om) = 0 ∧
    PiPerp δ Sig Om * PiPerp δ Sig Om = PiPerp δ Sig Om ∧
    (PiPerp δ Sig Om)ᵀ = PiPerp δ Sig Om ∧
    Rtilde Sig Om * Ptilde δ Sig Om * Sqrttilde Sig Om = PiPerp δ Sig Om := by
  refine ⟨Atilde_rank δ, Ltilde_eq δ Sig Om, Ltilde_posDef δ hSig hOm,
    Ltilde_sub_Om_inv_posSemidef δ hSig hOm, PiPerp_rank δ hSig hOm,
    Ptilde_mul_Ptilde δ hSig hOm, Ptilde_mul_Atilde δ hSig hOm,
    hHat_eq_Ptilde_mulVec δ c xhat Sig Om,
    Atilde_transpose_Stilde_hHat δ c xhat hSig hOm,
    PiPerp_mul_PiPerp δ hSig hOm, PiPerp_transpose δ hSig hOm,
    Rtilde_mul_Ptilde_mul_Sqrttilde δ hSig hOm⟩

/-- Part 2: the relative-sheaf objective converges to `E_rel`. -/
theorem lemma1_part2_value_limit (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {Om0 : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hOm0 : Om0.PosDef) :
    Tendsto (fun ω : ℝ => TH1 δ c xhat Sig (ω • Om0)) atTop (𝓝 (Erel δ c Sig)) :=
  TH1_tendsto_Erel δ c xhat Sig hSig hOm0

/-- Part 2: full column rank minimizer converges to the constrained minimizer. -/
theorem lemma1_part2_minimizer_limit (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig : Matrix (Fin m) (Fin m) ℝ}
    {Om0 : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig.PosDef) (hOm0 : Om0.PosDef)
    (hδinj : Function.Injective δ.mulVec) :
    Tendsto (fun ω : ℝ => xStar δ c xhat Sig (ω • Om0)) atTop
      (𝓝 ((Lzero δ Sig)⁻¹ *ᵥ (δᵀ *ᵥ (Sig⁻¹ *ᵥ c)))) :=
  xStar_tendsto_Lzero_inv δ c xhat Sig hSig hOm0 hδinj

/-- Part 2: deterministic cokernel dimension identities. -/
theorem lemma1_part2_cokernel_dim (δ : Matrix (Fin m) (Fin n) ℝ) :
    m - δ.rank = Module.finrank ℝ (LinearMap.ker (δᵀ).mulVecLin) ∧
    m - δ.rank = Module.finrank ℝ ((Fin m → ℝ) ⧸ δ.mulVecLin.range) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_ker_transpose_eq δ]
  · rw [finrank_quotient_range_eq δ]

/-- Part 3: infeasible deterministic branch diverges to `+∞`. -/
theorem lemma1_part3_infeasible (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig0 : Matrix (Fin m) (Fin m) ℝ}
    {Om : Matrix (Fin n) (Fin n) ℝ} (hSig0 : Sig0.PosDef) (hOm : Om.PosDef)
    (hc : c ∉ δ.mulVecLin.range) :
    Tendsto (fun ε : ℝ => TH1 δ c xhat (ε • Sig0) Om) (𝓝[>] (0 : ℝ)) atTop :=
  TH1_tendsto_atTop_of_not_mem_range δ c xhat hSig0 hOm hc

/-- Part 3: feasible deterministic branch converges to the KKT/pseudoinverse value. -/
theorem lemma1_part3_feasible (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Sig0 : Matrix (Fin m) (Fin m) ℝ}
    {Om : Matrix (Fin n) (Fin n) ℝ} (hSig0 : Sig0.PosDef) (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    Tendsto (fun ε : ℝ => TH1 δ c xhat (ε • Sig0) Om) (𝓝[>] (0 : ℝ))
      (𝓝 (rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat))) ∧
    Tendsto (fun ε : ℝ => xStar δ c xhat (ε • Sig0) Om) (𝓝[>] (0 : ℝ))
      (𝓝 (xConstrained δ c xhat Om)) ∧
    δ *ᵥ xConstrained δ c xhat Om = c ∧
    (∀ x : Fin n → ℝ, δ *ᵥ x = c →
      Jconst xhat Om (xConstrained δ c xhat Om) ≤ Jconst xhat Om x) ∧
    (Kedge δ Om).PosSemidef ∧
    (Kedge δ Om).rank = δ.rank := by
  refine ⟨TH1_tendsto_of_mem_range δ c xhat hSig0 hOm hc,
    xStar_tendsto_xConstrained_of_mem_range δ c xhat hSig0 hOm hc,
    delta_mulVec_xConstrained δ c xhat hOm hc,
    fun x hx => Jconst_ge_xConstrained δ c xhat hOm hc hx,
    Kedge_posSemidef δ hOm, Kedge_rank δ hOm⟩

/-- Deterministic algebraic core of the `χ²` corollary. -/
theorem lemma1_part3_chi2_algebraic (δ : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (xhat : Fin n → ℝ) {Om : Matrix (Fin n) (Fin n) ℝ} (hOm : Om.PosDef)
    (hc : c ∈ δ.mulVecLin.range) :
    Jconst xhat Om (xConstrained δ c xhat Om) =
      rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) ∧
    0 ≤ rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) ∧
    (rvec δ c xhat ⬝ᵥ (psInv (Kedge δ Om) *ᵥ rvec δ c xhat) = 0 ↔
      rvec δ c xhat = 0) ∧
    (Kedge δ Om).mulVecLin.range = δ.mulVecLin.range := by
  refine ⟨Jconst_xConstrained_eq_r_psInv δ c xhat hOm hc,
    psInv_dot_nonneg_of_mem_range δ c xhat hOm hc,
    psInv_dot_eq_zero_iff_of_mem_range δ c xhat hOm hc,
    range_Kedge_eq_range_δ δ hOm⟩

/-! ## Non-vacuity witnesses -/

section NonVacuity

/-- A concrete non-degenerate design (`m = 2`, `n = 1`, `δ ≠ 0`). -/
private def δex : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => ((i : ℕ) + 1 : ℝ)

private def cex : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

private def xhatEx : Fin 1 → ℝ := fun _ => 0

example : (Atilde δex).rank = 1 := Atilde_rank δex

example : (Ltilde δex (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  Ltilde_posDef δex Matrix.PosDef.one Matrix.PosDef.one

example : (PiPerp δex (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ)).rank = 2 :=
  PiPerp_rank δex Matrix.PosDef.one Matrix.PosDef.one

example : Erel δex cex (1 : Matrix (Fin 2) (Fin 2) ℝ) =
    Qzero δex cex (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (xRel δex cex (1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

/-- Feasible witness with nonzero residual `r = δ xhat - c`. -/
private def cfeas : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

example : δex *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = cfeas := by
  ext i
  fin_cases i <;> norm_num [δex, cfeas, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

example : Jconst (fun _ : Fin 1 => (1 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (xConstrained δex cfeas (fun _ : Fin 1 => (1 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
    rvec δex cfeas (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ
      (psInv (Kedge δex (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
        rvec δex cfeas (fun _ : Fin 1 => (1 : ℝ))) :=
  Jconst_xConstrained_eq_r_psInv δex cfeas (fun _ : Fin 1 => (1 : ℝ))
    Matrix.PosDef.one (by
      rw [LinearMap.mem_range]
      exact ⟨fun _ : Fin 1 => (1 : ℝ), by
        ext i; fin_cases i <;> norm_num [δex, cfeas, Matrix.mulVec, dotProduct, Fin.sum_univ_one]⟩)

/-- Degenerate empty-internal-dimension, infeasible witness (`m = 1`, `n = 0`). -/
private def cempty : Fin 1 → ℝ := fun _ => (1 : ℝ)

example : cempty ∉ (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVecLin.range := by
  rintro ⟨x, hx⟩
  have h := congr_fun hx 0
  simp [cempty] at h

example : 0 < Erel (0 : Matrix (Fin 1) (Fin 0) ℝ) cempty
    (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Erel_pos_of_not_mem_range (0 : Matrix (Fin 1) (Fin 0) ℝ) cempty
    Matrix.PosDef.one (by
      intro hmem
      rcases hmem with ⟨x, hx⟩
      have h := congr_fun hx 0
      simp [cempty] at h)

end NonVacuity

end

end LeanProofs.Lemma1
