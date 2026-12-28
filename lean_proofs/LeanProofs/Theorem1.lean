import LeanProofs.Theorem1.Core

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

section Main

variable {κ α β : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]
variable {d : κ → ℕ} {E : (k : κ) → Matrix α (Fin (d k)) ℝ}
variable {Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ}
variable (δ : Matrix α β ℝ) (c : α → ℝ)

/-- The leave-one-out drop statistic `ΔE_e = T_H1 - T_H1^{(-e)}`. -/
noncomputable def DeltaE (E : (k : κ) → Matrix α (Fin (d k)) ℝ)
    (Sig : (k : κ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (δ : Matrix α β ℝ) (c : α → ℝ) (k : κ) : ℝ :=
  Tstat E Sig δ c - Tremoved E Sig δ c k

lemma DeltaE_eq_deltaEStat (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    DeltaE E Sig δ c k = deltaEStat E Sig δ c k :=
  part1_deltaE_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k

/-- Theorem 1, preliminary: the Schur complement is positive semidefinite, the residual
block lies in its range, and `S_e = 0` forces `h_e = 0`. -/
theorem preliminary_schur_posdef_range
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (Smat E Sig δ k).PosSemidef ∧
    (∃ z : Fin (d k) → ℝ, Smat E Sig δ k *ᵥ z = hBlock E Sig δ c k) ∧
    (Smat E Sig δ k = 0 → hBlock E Sig δ c k = 0) := by
  refine ⟨Smat_posSemidef (E := E) (Sig := Sig) (δ := δ) hE hSig hL k, ?_, ?_⟩
  · exact Smat_range (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  · exact hBlock_eq_zero_of_Smat_eq_zero (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k

/-- Theorem 1, Part 1: exact leave-one-out obstruction drop. -/
theorem part1_leave_one_out_drop
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (∃ x0 : β → ℝ, looObj E Sig δ c k x0 = Tremoved E Sig δ c k) ∧
    (∀ x : β → ℝ, Tremoved E Sig δ c k ≤ looObj E Sig δ c k x) ∧
    DeltaE E Sig δ c k =
      hBlock E Sig δ c k ⬝ᵥ (psInv (Smat E Sig δ k) *ᵥ hBlock E Sig δ c k) ∧
    ((Smat E Sig δ k).PosDef →
      DeltaE E Sig δ c k =
        hBlock E Sig δ c k ⬝ᵥ ((Smat E Sig δ k)⁻¹ *ᵥ hBlock E Sig δ c k)) ∧
    (Smat E Sig δ k = 0 → DeltaE E Sig δ c k = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Tremoved_attained (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
  · intro x
    have := part1_lower_bound (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k x
    rw [Tremoved_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    exact this
  · rw [DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    rfl
  · intro hS
    rw [DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    exact deltaE_eq_inv_of_posDef (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k hS
  · intro hS0
    rw [DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    exact deltaE_eq_zero_of_Smat_eq_zero (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k hS0

/-- Theorem 1, Part 2: unified edge and agent localization. -/
theorem part2_observation_localization
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ)
    (Q : Matrix β (Fin (d k)) ℝ) (xhat : β → ℝ)
    (hA : A E δ k = Qᵀ) (hc : (E k)ᵀ *ᵥ c = Qᵀ *ᵥ xhat) :
    Smat E Sig δ k = Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q ∧
    hBlock E Sig δ c k = Qᵀ *ᵥ (xhat - xStar E Sig δ c) ∧
    DeltaE E Sig δ c k =
      (Qᵀ *ᵥ (xhat - xStar E Sig δ c)) ⬝ᵥ
        (psInv (Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q) *ᵥ
          (Qᵀ *ᵥ (xhat - xStar E Sig δ c))) ∧
    ((Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q).PosDef →
      DeltaE E Sig δ c k =
        (Qᵀ *ᵥ (xhat - xStar E Sig δ c)) ⬝ᵥ
          ((Sig k - Qᵀ * (L E Sig δ)⁻¹ * Q)⁻¹ *ᵥ
            (Qᵀ *ᵥ (xhat - xStar E Sig δ c)))) := by
  refine ⟨obs_Smat_eq (E := E) (δ := δ) k Q hA,
    obs_hBlock_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE k Q xhat hA hc, ?_, ?_⟩
  · rw [DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    exact deltaE_obs_eq (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k Q xhat hA hc
  · intro hS
    rw [DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    exact deltaE_obs_eq_inv (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k Q xhat hA hc hS

/-- Theorem 1, Part 3: deterministic Gaussian profile-likelihood optimality. -/
theorem part3_glrt_optimality
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    supLogLikH0 E Sig δ c k =
      gaussConst E Sig - (1 / 2) * Tstat E Sig δ c ∧
    supLogLikH1 E Sig δ c k =
      gaussConst E Sig - (1 / 2) * Tremoved E Sig δ c k ∧
    2 * Real.log (supLikelihoodH1 E Sig δ c k / supLikelihoodH0 E Sig δ c k) =
      DeltaE E Sig δ c k := by
  refine ⟨supLogLikH0_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k,
    supLogLikH1_eq (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k, ?_⟩
  calc 2 * Real.log (supLikelihoodH1 E Sig δ c k / supLikelihoodH0 E Sig δ c k)
      = deltaEStat E Sig δ c k :=
        part3_glrt_log_ratio (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k
    _ = DeltaE E Sig δ c k :=
        (DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k).symm

/-- Remark 3, null covariance and rank identities. -/
theorem null_covariance_rank_identities
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) :
    (E k)ᵀ * P E Sig δ * SigBar E Sig * (P E Sig δ)ᵀ * E k = Smat E Sig δ k ∧
    (Smat E Sig δ k).rank = (Qblock E Sig δ k).rank :=
  ⟨covariance_block_eq_Smat (E := E) (Sig := Sig) (δ := δ) hE hSig hL k,
    rank_Smat_eq_rank_Qblock (E := E) (Sig := Sig) (δ := δ) hE hSig hL k⟩

/-- Remark 3, noiseless leverage blind-spot identities. -/
theorem remark3_leverage_blind_spot
    (hE : BlockDecomp d E) (hSig : ∀ k, (Sig k).PosDef)
    (hL : (L E Sig δ).PosDef) (k : κ) (xtrue : β → ℝ) (Δ : Fin (d k) → ℝ)
    (hnoise : c = δ *ᵥ xtrue + E k *ᵥ Δ) :
    let tildeΔ : Fin (d k) → ℝ := matInvSqrt (Sig k) *ᵥ Δ
    let H : Matrix (Fin (d k)) (Fin (d k)) ℝ := Hmat E Sig δ k
    hBlock E Sig δ c k ⬝ᵥ ((Sig k)⁻¹ *ᵥ hBlock E Sig δ c k) =
      tildeΔ ⬝ᵥ ((1 - H) *ᵥ ((1 - H) *ᵥ tildeΔ)) ∧
    DeltaE E Sig δ c k = tildeΔ ⬝ᵥ ((1 - H) *ᵥ tildeΔ) ∧
    Tstat E Sig δ c = tildeΔ ⬝ᵥ ((1 - H) *ᵥ tildeΔ) ∧
    Smat E Sig δ k = matSqrt (Sig k) * (1 - H) * matSqrt (Sig k) ∧
    Hᵀ = H := by
  intro tildeΔ H
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact whitened_norm_noiseless (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k xtrue Δ hnoise
  · rw [DeltaE_eq_deltaEStat (E := E) (Sig := Sig) (δ := δ) (c := c) hE hSig hL k]
    exact deltaE_noiseless_eq (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k xtrue Δ hnoise
  · exact Tstat_noiseless_eq (E := E) (Sig := Sig) (δ := δ) (c := c)
      hE hSig hL k xtrue Δ hnoise
  · exact Smat_eq_sqrt_one_minus_H (E := E) (Sig := Sig) (δ := δ) hE hSig hL k
  · exact Hmat_transpose (E := E) (Sig := Sig) (δ := δ) hSig hL k

end Main

end LeanProofs.Theorem1
