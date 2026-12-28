import Mathlib

/-! # Proposition 1, Part 3: F-calibration and split-conformal Type-I control

This file formalizes

* the variance contradiction refuting the literal claim `T_{H^1}/q ~ F_{q,ν}` in
  `paper/sections/03_framework.tex` line 126;
* the corrected finite-sample ratio law using Mathlib's gamma measure;
* the finite-sample split-conformal rank and Type-I control theorem with ties,
  order statistics, and the `+\infty` convention;
* the small-`α` (`M = 1`, `α = 0.1`) counterexample showing why `+\infty` is
  indispensable.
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

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Matrix Real Topology

namespace LeanProofs.Prop1

noncomputable section

/-! ### Part 3.1: F-calibration variance refutation -/

/-- Variance of `T_{H^1}/q` when `T_{H^1} ~ χ²_q`. -/
def chiSqScaledVar (q : ℝ) : ℝ := 2 / q

/-- Closed-form variance of `F_{q,ν}` for `ν > 4`. -/
def fVarianceFormula (q ν : ℝ) : ℝ :=
  2 * ν ^ 2 * (q + ν - 2) / (q * (ν - 2) ^ 2 * (ν - 4))

/-- Closed-form mean of `F_{q,ν}` for `ν > 2`. -/
def fMeanFormula (ν : ℝ) : ℝ := ν / (ν - 2)

/-- At `q = 2, ν = 5`, the chi-square-scaled variance is `1` while the `F_{2,5}`
variance is `125/9`; hence the literal line-126 law is impossible. -/
theorem literal_F_claim_variance_refutation :
    chiSqScaledVar 2 = 1 ∧ fVarianceFormula 2 5 = 125 / 9 ∧
      chiSqScaledVar 2 ≠ fVarianceFormula 2 5 := by
  unfold chiSqScaledVar fVarianceFormula
  norm_num

theorem literal_F_claim_mean_refutation :
    fMeanFormula 5 = 5 / 3 ∧ fMeanFormula 5 ≠ 1 := by
  unfold fMeanFormula
  norm_num

/-- Central chi-square distribution with `ν` degrees of freedom as `Gamma(ν/2, 1/2)`. -/
def chiSqMeasure (ν : ℝ) : Measure ℝ :=
  gammaMeasure (ν / 2) (1 / 2)

/-- The central `F_{q,ν}` law as the pushforward of an independent chi-square pair. -/
def fDistMeasure (q ν : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => (p.1 / q) / (p.2 / ν))
    ((chiSqMeasure q).prod (chiSqMeasure ν))

/-- Corrected finite-sample `F` ratio law: if `X ~ χ²_q` and `Y ~ χ²_ν` are
independent then `(X/q)/(Y/ν)` has law `F_{q,ν}`. -/
theorem corrected_F_ratio_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) {q ν : ℝ} (hq : 0 < q) (hν : 0 < ν)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX : HasLaw X (chiSqMeasure q) P)
    (hY : HasLaw Y (chiSqMeasure ν) P)
    (hIndep : IndepFun X Y P) :
    HasLaw (fun ω => (X ω / q) / (Y ω / ν)) (fDistMeasure q ν) P := by
  have hpair : P.map (fun ω => (X ω, Y ω)) = (chiSqMeasure q).prod (chiSqMeasure ν) := by
    have h := hIndep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    rw [hX.map_eq, hY.map_eq] at h
    exact h
  have hmeasRatio : Measurable (fun p : ℝ × ℝ => (p.1 / q) / (p.2 / ν)) := by
    fun_prop
  have hmeasPair : Measurable (fun ω => (X ω, Y ω)) := Measurable.prod hXm hYm
  have hcomp : (fun ω => (X ω / q) / (Y ω / ν))
      = (fun p : ℝ × ℝ => (p.1 / q) / (p.2 / ν)) ∘ (fun ω => (X ω, Y ω)) := rfl
  have hmap : P.map (fun ω => (X ω / q) / (Y ω / ν)) = fDistMeasure q ν := by
    unfold fDistMeasure
    rw [hcomp, ← hpair, Measure.map_map hmeasRatio hmeasPair]
  have hmeasRat : Measurable (fun ω => (X ω / q) / (Y ω / ν)) := by
    fun_prop
  exact ⟨hmeasRat.aemeasurable, hmap⟩

/-- The chi-square law gives zero mass to `{0}`, so the ratio denominator is
nonzero almost surely in the independent chi-square model. -/
lemma chiSqMeasure_zero_singleton (ν : ℝ) : chiSqMeasure ν {0} = 0 := by
  unfold chiSqMeasure gammaMeasure
  rw [withDensity_apply _ (measurableSet_singleton 0)]
  simp

/-! ### Part 3.2: Conformal threshold and order statistics -/

/-- Conformal rank `k = ⌈(1 - α)(M + 1)⌉`. -/
noncomputable def kConf (M : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil ((1 - α) * (M + 1))

lemma kConf_pos {M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 ≤ kConf M α := by
  unfold kConf
  have hpos : 0 < (1 - α) * ((M : ℝ) + 1) := by
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have := Nat.ceil_pos.mpr hpos
  omega

lemma kConf_le_succ {M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    kConf M α ≤ M + 1 := by
  unfold kConf
  rw [Nat.ceil_le]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hα : 0 ≤ 1 - α := by linarith
  push_cast
  nlinarith

lemma kConf_eq_succ_iff {M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    kConf M α = M + 1 ↔ α < 1 / ((M : ℝ) + 1) := by
  unfold kConf
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  constructor
  · intro hEq
    have hlt : ((M + 1 - 1 : ℕ) : ℝ) < (1 - α) * (M + 1) := by
      have h := (Nat.ceil_eq_iff (by omega : M + 1 ≠ 0)).mp hEq
      nlinarith
    have hMs : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
    rw [hMs] at hlt
    rw [lt_div_iff₀ hMpos]
    nlinarith
  · intro hα
    have hMlt : (M : ℝ) < (1 - α) * (M + 1) := by
      rw [lt_div_iff₀ hMpos] at hα
      nlinarith
    have hs : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
    rw [Nat.ceil_eq_iff (by omega : M + 1 ≠ 0)]
    refine ⟨?_, ?_⟩
    · rw [hs]; linarith
    · have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
      have hlt2 : (1 - α) * ((M : ℝ) + 1) < (M : ℝ) + 1 := by nlinarith
      have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

/-- Sorted calibration values with multiplicities. -/
noncomputable def sortedVals {M : ℕ} (x : Fin M → ℝ) : List ℝ :=
  (((List.finRange M).map x).mergeSort (fun a b => decide (a ≤ b)))

lemma sortedVals_perm {M : ℕ} (x : Fin M → ℝ) :
    (sortedVals x).Perm ((List.finRange M).map x) := by
  unfold sortedVals
  exact List.mergeSort_perm _ _

lemma sortedVals_length {M : ℕ} (x : Fin M → ℝ) : (sortedVals x).length = M := by
  simpa using (sortedVals_perm x).length_eq

lemma sortedVals_sortedLE {M : ℕ} (x : Fin M → ℝ) : (sortedVals x).SortedLE := by
  unfold sortedVals
  exact List.sortedLE_mergeSort

lemma sortedVals_get_le {M : ℕ} (x : Fin M → ℝ) {i j : ℕ}
    (hi : i < (sortedVals x).length) (hj : j < (sortedVals x).length) (hij : i ≤ j) :
    (sortedVals x)[i] ≤ (sortedVals x)[j] :=
  (sortedVals_sortedLE x).getElem_le_getElem_of_le (hi := hi) (hj := hj) hij

/-- The conformal threshold (P3-10), including the `+\infty` convention. -/
noncomputable def confThreshold (M : ℕ) (α : ℝ) (x : Fin M → ℝ) : WithTop ℝ :=
  if h : kConf M α ≤ M then
    if h1 : 1 ≤ kConf M α then
      ((sortedVals x).get ⟨kConf M α - 1, by rw [sortedVals_length]; omega⟩ : ℝ)
    else
      ⊤
  else
    ⊤

lemma confThreshold_eq_top_iff {M : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : Fin M → ℝ) :
    confThreshold M α x = ⊤ ↔ α < 1 / ((M : ℝ) + 1) := by
  have hk1 : 1 ≤ kConf M α := kConf_pos hα0 hα1
  have hks : kConf M α ≤ M + 1 := kConf_le_succ hα0 hα1
  unfold confThreshold
  by_cases hk : kConf M α ≤ M
  · rw [dite_eq_left hk]
    rw [dite_eq_left hk1]
    constructor
    · intro htop
      exact absurd htop (by simp)
    · intro hlt
      have hEq : kConf M α = M + 1 := (kConf_eq_succ_iff hα0 hα1).mpr hlt
      omega
  · rw [dite_eq_right hk]
    constructor
    · intro _
      exact (kConf_eq_succ_iff hα0 hα1).mp (by omega)
    · intro _; rfl

lemma countP_eq_length_of_forall {α : Type*} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true) : l.countP p = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : p a = true := h a (by simp)
      have ht : ∀ b ∈ t, p b = true := fun b hb => h b (by simp [hb])
      simp [ih ht, ha]

lemma countP_take_eq {l : List ℝ} {x0 : ℝ} {k : ℕ} (hk : k ≤ l.length)
    (h : ∀ i : Fin k, l.get ⟨i.val, lt_of_lt_of_le i.isLt (by simpa using hk)⟩ < x0) :
    (l.take k).countP (fun v => decide (v < x0)) = k := by
  rw [countP_eq_length_of_forall]
  · rw [List.length_take, Nat.min_eq_left hk]
  · intro v hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have hjlen : j < l.length := by
      rw [List.length_take, Nat.min_eq_left hk] at hj
      exact lt_of_lt_of_le hj hk
    have hjk : j < k := by
      rw [List.length_take, Nat.min_eq_left hk] at hj
      exact hj
    have hx : l[j] < x0 := h ⟨j, hjk⟩
    have hget : (l.take k)[j] = l[j] := List.getElem_take
    simp [hget, hx]

lemma countP_finRange_map {M : ℕ} (x : Fin M → ℝ) (x0 : ℝ) :
    ((List.finRange M).map x).countP (fun v => decide (v < x0))
      = (Finset.univ.filter (fun i : Fin M => x i < x0)).card := by
  rw [List.countP_map]
  change List.countP (fun i : Fin M => decide (x i < x0)) (List.finRange M)
    = (Finset.univ.filter (fun i : Fin M => x i < x0)).card
  rw [← List.Nodup.card_eq_countP (P := fun i : Fin M => x i < x0)
    (List.nodup_finRange M)]
  congr 1
  ext i
  simp

/-- Key order-statistic property: exceeding the `k`-th order statistic implies at
least `k` calibration values are strictly smaller. -/
lemma orderStat_card_ge {M : ℕ} (x : Fin M → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M)
    {x0 : ℝ}
    (hgt : x0 > (sortedVals x).get ⟨k - 1, by rw [sortedVals_length]; omega⟩) :
    k ≤ (Finset.univ.filter (fun j : Fin M => x j < x0)).card := by
  set l := sortedVals x
  have hlen : l.length = M := sortedVals_length x
  have hkm : k ≤ l.length := by simpa [hlen] using hkM
  have hidx : k - 1 < l.length := by omega
  have hmono : Monotone l.get := (sortedVals_sortedLE x).monotone_get
  have hlt : ∀ i : Fin k,
      l.get ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ < x0 := by
    intro i
    have hile : i.val ≤ k - 1 := by omega
    have hle : l.get ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ ≤ l.get ⟨k - 1, hidx⟩ := hmono hile
    exact lt_of_le_of_lt hle hgt
  have htake : (l.take k).countP (fun v => decide (v < x0)) = k :=
    countP_take_eq hkm hlt
  have hle_count : k ≤ l.countP (fun v => decide (v < x0)) := by
    calc
      k = (l.take k).countP (fun v => decide (v < x0)) := htake.symm
      _ ≤ (l.take k).countP (fun v => decide (v < x0))
            + (l.drop k).countP (fun v => decide (v < x0)) := Nat.le_add_right _ _
      _ = l.countP (fun v => decide (v < x0)) := by
        rw [← List.countP_append, List.take_append_drop]
  have hperm_count : l.countP (fun v => decide (v < x0))
      = ((List.finRange M).map x).countP (fun v => decide (v < x0)) :=
    (sortedVals_perm x).countP_eq _
  rw [hperm_count, countP_finRange_map] at hle_count
  exact hle_count

/-! ### Part 3.3: Rank uniformity from exchangeability -/

/-- If a rank vector is almost surely a permutation of `Fin n` and has
exchangeable marginals, then each coordinate is uniform on `Fin n`. -/
lemma uniform_rank_of_marginal_symmetry
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    (R : Ω → Fin n → Fin n)
    (hRmeas : ∀ i, Measurable fun ω => R ω i)
    (hperm : P.real {ω | ¬ Function.Bijective (R ω)} = 0)
    (hflag : ∀ (perm : Equiv.Perm (Fin n)) (i r : Fin n),
      P.real {ω | R ω (perm i) = r} = P.real {ω | R ω i = r}) :
    ∀ i r : Fin n, P.real {ω | R ω i = r} = 1 / (n : ℝ) := by
  intro i0 r
  have hRall : Measurable (fun ω => fun i => R ω i) := measurable_pi_iff.mpr hRmeas
  let B : Set Ω := {ω | Function.Bijective (R ω)}
  have hBcompl : P.real Bᶜ = 0 := by
    rw [show Bᶜ = {ω : Ω | ¬ Function.Bijective (R ω)} from rfl]
    exact hperm
  have hBmeas : MeasurableSet B := by
    have hpre : B = (fun ω => fun i => R ω i) ⁻¹'
        {f : Fin n → Fin n | Function.Bijective f} := rfl
    rw [hpre]
    exact hRall ((Set.toFinite _).measurableSet)
  have hBreal : P.real B = 1 := by
    have hc := measureReal_compl (μ := P) hBmeas
    have hu : P.real (Set.univ : Set Ω) = 1 := by simp
    linarith
  let A : Fin n → Set Ω := fun i => {ω | R ω i = r}
  have hAmeas : ∀ i, MeasurableSet (A i) := by
    intro i
    exact (measurableSet_singleton r).preimage (hRmeas i)
  have hsym : ∀ i j, P.real (A i) = P.real (A j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have h := hflag (Equiv.swap i j) i r
      have hswap : Equiv.swap i j i = j := Equiv.swap_apply_left i j
      have hset : ({ω : Ω | R ω (Equiv.swap i j i) = r} : Set Ω) = A j := by
        ext ω
        simp [A, hswap]
      rw [hset] at h
      exact h.symm
  let C : Fin n → Set Ω := fun i => A i ∩ B
  have hCmeas : ∀ i, MeasurableSet (C i) := fun i => (hAmeas i).inter hBmeas
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    change Disjoint (C i) (C j)
    rw [Set.disjoint_left]
    intro ω hωi hωj
    have hbij : Function.Bijective (R ω) := hωi.2
    have hri : R ω i = r := hωi.1
    have hrj : R ω j = r := hωj.1
    exact hij (hbij.1 (by rw [hri, hrj]))
  have hCunion : (⋃ i, C i) = B := by
    ext ω
    constructor
    · intro hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨i, _, hB⟩ := hmem
      exact hB
    · intro hωB
      rw [Set.mem_iUnion]
      obtain ⟨i, hi⟩ := hωB.2 r
      refine ⟨i, ?_, hωB⟩
      simpa [A] using hi
  have hCi_eq : ∀ i, P.real (C i) = P.real (A i) := by
    intro i
    have hCsubA : C i ⊆ A i := Set.inter_subset_left
    have hAle : P.real (A i) ≤ P.real (C i) := by
      have hsubset : A i ⊆ C i ∪ (A i \ C i) := by
        intro ω hω
        by_cases hCi : ω ∈ C i
        · exact Or.inl hCi
        · exact Or.inr ⟨hω, hCi⟩
      have h1 : P.real (A i) ≤ P.real (C i ∪ (A i \ C i)) :=
        measureReal_mono hsubset (measure_ne_top P _)
      have h2 : P.real (C i ∪ (A i \ C i))
          ≤ P.real (C i) + P.real (A i \ C i) := measureReal_union_le _ _
      have hdiff_zero : P.real (A i \ C i) = 0 := by
        have hsub : A i \ C i ⊆ Bᶜ := by
          intro ω hω
          exact fun hB => hω.2 ⟨hω.1, hB⟩
        have hle : P.real (A i \ C i) ≤ P.real Bᶜ :=
          measureReal_mono hsub (measure_ne_top P _)
        exact le_antisymm (le_trans hle (le_of_eq hBcompl)) measureReal_nonneg
      linarith
    exact le_antisymm (measureReal_mono hCsubA (measure_ne_top P _)) hAle
  have hsum : P.real B = ∑ i : Fin n, P.real (C i) := by
    rw [← hCunion]
    exact measureReal_iUnion_fintype hCdisj hCmeas
  have hsum' : ∑ i : Fin n, P.real (A i0) = P.real B := by
    calc
      ∑ i : Fin n, P.real (A i0) = ∑ i : Fin n, P.real (C i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hsym i i0, hCi_eq i]
      _ = P.real B := hsum.symm
  have hp : (n : ℝ) * P.real (A i0) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum'
    linarith
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  change P.real {ω | R ω i0 = r} = 1 / (n : ℝ)
  rw [eq_div_iff hnR]
  linarith


/-! ### Part 3.4: Generic finite-order ranks and lex tie-breaking -/

/-- Rank count of `i` in a linear order `f : Fin n → α`. -/
noncomputable def orderRankCount {α : Type*} [LinearOrder α] {n : ℕ}
    (f : Fin n → α) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin n => f j < f i)).card

lemma orderRankCount_lt {α : Type*} [LinearOrder α] {n : ℕ} (hn : 0 < n)
    (f : Fin n → α) (i : Fin n) : orderRankCount f i < n := by
  classical
  unfold orderRankCount
  have hsub : Finset.univ.filter (fun j : Fin n => f j < f i)
      ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hji
    subst hji
    exact lt_irrefl (f j) hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hcard
  omega

lemma orderRankCount_lt_of_lt {α : Type*} [LinearOrder α] {n : ℕ}
    (f : Fin n → α) {i j : Fin n} (hij : f j < f i) :
    orderRankCount f j < orderRankCount f i := by
  classical
  unfold orderRankCount
  set Sj := Finset.univ.filter (fun k : Fin n => f k < f j) with hSj
  set Si := Finset.univ.filter (fun k : Fin n => f k < f i) with hSi
  have hjSi : j ∈ Si := by
    simp only [hSi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hij
  have hsub : Sj ⊆ Si.erase j := by
    intro k hk
    simp only [hSj, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkj : f k < f j := hk
    have hkij : f k < f i := lt_trans hkj hij
    have hkne : k ≠ j := by
      intro hkj_eq
      subst hkj_eq
      exact lt_irrefl (f k) hkj
    simp only [Finset.mem_erase, hSi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hkne, hkij⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hjSi] at hcard
  have hSi_pos : 0 < Si.card := Finset.card_pos.mpr ⟨j, hjSi⟩
  omega

/-- The `Fin n`-valued rank attached to an injective finite linear order. -/
noncomputable def orderRankCountFin {α : Type*} [LinearOrder α] {n : ℕ} (hn : 0 < n)
    (f : Fin n → α) (i : Fin n) : Fin n :=
  ⟨orderRankCount f i, orderRankCount_lt hn f i⟩

lemma orderRankCountFin_bijective {α : Type*} [LinearOrder α] {n : ℕ} (hn : 0 < n)
    (f : Fin n → α) (hf : Function.Injective f) :
    Function.Bijective (orderRankCountFin hn f) := by
  have hinj : Function.Injective (orderRankCountFin hn f) := by
    intro i j hij
    have hval : orderRankCount f i = orderRankCount f j := congrArg Fin.val hij
    by_contra hne
    have hne_f : f i ≠ f j := fun h => hne (hf h)
    rcases lt_or_gt_of_ne hne_f with hlt | hgt
    · have := orderRankCount_lt_of_lt f hlt
      omega
    · have := orderRankCount_lt_of_lt f hgt
      omega
  exact Finite.injective_iff_bijective.mp hinj

/-- The lexicographic tie-broken observation key `(X_i, B_i)`. -/
def pairKey {Ω : Type*} {n : ℕ} (X B : Ω → Fin n → ℝ) (ω : Ω) (i : Fin n) :
    Lex (ℝ × ℝ) :=
  toLex (X ω i, B ω i)

/-- The tie-broken rank of observation `i`. -/
noncomputable def rankPair {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X B : Ω → Fin n → ℝ) (ω : Ω) (i : Fin n) : Fin n :=
  orderRankCountFin hn (fun j => pairKey X B ω j) i

lemma rankPair_val {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X B : Ω → Fin n → ℝ) (ω : Ω) (i : Fin n) :
    (rankPair hn X B ω i).val = orderRankCount (fun j => pairKey X B ω j) i :=
  rfl

lemma rankPair_bijective_of_pairKey_injective {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X B : Ω → Fin n → ℝ) (ω : Ω)
    (hinj : Function.Injective (fun i => pairKey X B ω i)) :
    Function.Bijective (rankPair hn X B ω) :=
  orderRankCountFin_bijective hn (fun j => pairKey X B ω j) hinj

lemma measurable_pairKey_lt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X B : Ω → Fin n → ℝ}
    (hX : ∀ i, Measurable fun ω => X ω i)
    (hB : ∀ i, Measurable fun ω => B ω i) (i j : Fin n) :
    MeasurableSet {ω : Ω | pairKey X B ω j < pairKey X B ω i} := by
  have hset : {ω : Ω | pairKey X B ω j < pairKey X B ω i}
      = {ω : Ω | X ω j < X ω i ∨ (X ω j = X ω i ∧ B ω j < B ω i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, pairKey]
    rw [Prod.Lex.toLex_lt_toLex]
  rw [hset]
  exact (measurableSet_lt (hX j) (hX i)).union
    ((measurableSet_eq_fun (hX j) (hX i)).inter (measurableSet_lt (hB j) (hB i)))

lemma measurable_orderRankCount_real {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    [LinearOrder α] {n : ℕ} {f : Ω → Fin n → α}
    (hlt : ∀ i j : Fin n, MeasurableSet {ω : Ω | f ω j < f ω i}) (i : Fin n) :
    Measurable fun ω : Ω => ((Finset.univ.filter
      (fun j : Fin n => f ω j < f ω i)).card : ℝ) := by
  classical
  have hsum : ∀ ω : Ω, ((Finset.univ.filter
      (fun j : Fin n => f ω j < f ω i)).card : ℝ)
      = ∑ j : Fin n, (if f ω j < f ω i then (1 : ℝ) else 0) := by
    intro ω
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> norm_num
  have hF : Measurable fun ω : Ω => ∑ j : Fin n,
      ({ω : Ω | f ω j < f ω i}.indicator (fun _ : Ω => (1 : ℝ))) ω :=
    Finset.measurable_sum Finset.univ (fun j _ =>
      (measurable_const (a := (1 : ℝ))).indicator (hlt i j))
  convert hF using 1
  ext ω
  rw [hsum ω]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : f ω j < f ω i <;> simp [Set.indicator, h]

lemma measurable_rankPair_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {X B : Ω → Fin n → ℝ}
    (hX : ∀ i, Measurable fun ω => X ω i)
    (hB : ∀ i, Measurable fun ω => B ω i) (i : Fin n) :
    Measurable fun ω : Ω => rankPair hn X B ω i := by
  apply measurable_to_countable'
  intro r
  have hcast : Measurable fun ω : Ω =>
      ((Finset.univ.filter (fun j : Fin n => pairKey X B ω j < pairKey X B ω i)).card : ℝ) :=
    measurable_orderRankCount_real (f := fun ω j => pairKey X B ω j)
      (fun i j => measurable_pairKey_lt hX hB i j) i
  have hset : {ω : Ω | rankPair hn X B ω i = r}
      = {ω : Ω | ((Finset.univ.filter
          (fun j : Fin n => pairKey X B ω j < pairKey X B ω i)).card : ℕ) = r.val} := by
    ext ω
    constructor
    · intro h
      have hval : (rankPair hn X B ω i).val = r.val := by rw [h]
      simpa [rankPair_val, orderRankCount] using hval
    · intro h
      apply Fin.ext
      simpa [rankPair_val, orderRankCount] using h
  change MeasurableSet {ω : Ω | rankPair hn X B ω i = r}
  rw [hset]
  have hset2 : {ω : Ω | ((Finset.univ.filter
        (fun j : Fin n => pairKey X B ω j < pairKey X B ω i)).card : ℕ) = r.val}
      = {ω : Ω | ((Finset.univ.filter
        (fun j : Fin n => pairKey X B ω j < pairKey X B ω i)).card : ℝ) = (r.val : ℝ)} := by
    ext ω
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  rw [hset2]
  exact hcast (measurableSet_singleton (r.val : ℝ))

/-- Lexicographic rank equivariance under a coordinate permutation action. -/
lemma rankPair_equivariant {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X B : Ω → Fin n → ℝ) (act : Ω → Ω) (σ : Equiv.Perm (Fin n))
    (hXact : ∀ ω i, X (act ω) i = X ω (σ i))
    (hBact : ∀ ω i, B (act ω) i = B ω (σ i))
    (ω : Ω) (i : Fin n) :
    rankPair hn X B (act ω) i = rankPair hn X B ω (σ i) := by
  classical
  refine Fin.ext ?_
  rw [rankPair_val, rankPair_val]
  unfold orderRankCount
  have hkey : ∀ j : Fin n, pairKey X B (act ω) j = pairKey X B ω (σ j) := by
    intro j
    unfold pairKey
    rw [hXact, hBact]
  have hstep1 : (Finset.univ.filter (fun j : Fin n =>
        pairKey X B (act ω) j < pairKey X B (act ω) i))
      = (Finset.univ.filter (fun j : Fin n =>
        pairKey X B ω (σ j) < pairKey X B ω (σ i))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hkey j, hkey i]
  rw [hstep1]
  have hreindex : (Finset.univ.filter (fun j : Fin n =>
        pairKey X B ω (σ j) < pairKey X B ω (σ i))).card
      = (Finset.univ.filter (fun k : Fin n =>
        pairKey X B ω k < pairKey X B ω (σ i))).card := by
    refine Finset.card_bij (fun a _ => σ a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha
    · intro a _ b _ hab
      exact σ.injective hab
    · intro b hb
      refine ⟨σ.symm b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      simpa using hb
  rw [hreindex]

/-- Exchangeability of the lexicographically tie-broken observations under a
measure-preserving coordinate-permutation action. -/
lemma rankPair_marginal_symmetry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) (X B : Ω → Fin n → ℝ)
    (hXmeas : ∀ i, Measurable fun ω => X ω i)
    (hBmeas : ∀ i, Measurable fun ω => B ω i)
    (act : Equiv.Perm (Fin n) → Ω → Ω)
    (hact_meas : ∀ σ, Measurable (act σ))
    (hact_pres : ∀ σ, P.map (act σ) = P)
    (hXact : ∀ σ ω i, X (act σ ω) i = X ω (σ i))
    (hBact : ∀ σ ω i, B (act σ ω) i = B ω (σ i))
    (σ : Equiv.Perm (Fin n)) (i r : Fin n) :
    P.real {ω : Ω | rankPair hn X B ω (σ i) = r}
      = P.real {ω : Ω | rankPair hn X B ω i = r} := by
  have hRmeas : ∀ j, Measurable fun ω : Ω => rankPair hn X B ω j :=
    fun j => measurable_rankPair_apply hn hXmeas hBmeas j
  have hAmeas : MeasurableSet {ω : Ω | rankPair hn X B ω i = r} :=
    (measurableSet_singleton r).preimage (hRmeas i)
  have hset : {ω : Ω | rankPair hn X B ω (σ i) = r}
      = (act σ) ⁻¹' {ω : Ω | rankPair hn X B ω i = r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [rankPair_equivariant hn X B (act σ) σ (hXact σ) (hBact σ) ω i]
  rw [hset]
  have hmap := map_measureReal_apply (μ := P) (hact_meas σ) hAmeas
  rw [hact_pres σ] at hmap
  exact hmap.symm


/-! ### Part 3.5: Split-conformal Type-I control -/

lemma card_fin_ge {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun r : Fin n => k ≤ r.val)).card = n - k := by
  have hIco : (Finset.univ.filter (fun r : Fin n => k ≤ r.val)).card
      = ((Finset.range n).filter (fun v : ℕ => k ≤ v)).card := by
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨r.isLt, hr⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      exact ⟨⟨v, hv.1⟩, by simp [hv.2], rfl⟩
  rw [hIco]
  have hrange : ((Finset.range n).filter (fun v : ℕ => k ≤ v)) = Finset.Ico k n := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hrange, Nat.card_Ico]

lemma conformal_type_one_algebra {M : ℕ} {α : ℝ} (hα0 : 0 < α) :
    ((M + 1 - kConf M α : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ α := by
  have hk_le : kConf M α ≤ M + 1 := by
    unfold kConf
    rw [Nat.ceil_le]
    have hM : (0 : ℝ) ≤ M := by positivity
    push_cast
    nlinarith
  have hle : (1 - α) * ((M + 1 : ℕ) : ℝ) ≤ (kConf M α : ℝ) := by
    have := Nat.le_ceil ((1 - α) * ((M + 1 : ℕ) : ℝ))
    simpa [kConf] using this
  have hnpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hsub : ((M + 1 - kConf M α : ℕ) : ℝ)
      = ((M + 1 : ℕ) : ℝ) - (kConf M α : ℝ) := by
    rw [Nat.cast_sub hk_le]
  rw [hsub, div_le_iff₀ hnpos]
  nlinarith

/-- Complete finite-sample split-conformal Type-I control with lexicographic
tie-breaking (Theorem P3, Section 9.2). -/
theorem conformal_type_one_control
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (X B : Ω → Fin (M + 1) → ℝ)
    (hXmeas : ∀ i, Measurable fun ω => X ω i)
    (hBmeas : ∀ i, Measurable fun ω => B ω i)
    (act : Equiv.Perm (Fin (M + 1)) → Ω → Ω)
    (hact_meas : ∀ σ, Measurable (act σ))
    (hact_pres : ∀ σ, P.map (act σ) = P)
    (hXact : ∀ σ ω i, X (act σ ω) i = X ω (σ i))
    (hBact : ∀ σ ω i, B (act σ ω) i = B ω (σ i))
    (hdistinct : P.real {ω | ¬ Function.Injective (fun i => pairKey X B ω i)} = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω : Ω | (X ω 0 : WithTop ℝ) >
      confThreshold M α (fun j : Fin M => X ω (Fin.succ j))} ≤ α := by
  classical
  let n : ℕ := M + 1
  have hn : 0 < n := Nat.succ_pos M
  let R : Ω → Fin n → Fin n := fun ω i => rankPair hn X B ω i
  let xcal : Ω → Fin M → ℝ := fun ω j => X ω (Fin.succ j)
  let E : Set Ω := {ω : Ω | (X ω 0 : WithTop ℝ) > confThreshold M α (xcal ω)}
  let G : Set Ω := {ω : Ω | Function.Injective (fun i => pairKey X B ω i)}
  have hRmeas : ∀ i, Measurable fun ω : Ω => R ω i :=
    fun i => measurable_rankPair_apply hn hXmeas hBmeas i
  have hflag : ∀ (σ : Equiv.Perm (Fin n)) (i r : Fin n),
      P.real {ω : Ω | R ω (σ i) = r} = P.real {ω : Ω | R ω i = r} := by
    intro σ i r
    exact rankPair_marginal_symmetry hn X B hXmeas hBmeas act hact_meas hact_pres
      hXact hBact σ i r
  have hRbad_sub : {ω : Ω | ¬ Function.Bijective (R ω)} ⊆
      {ω : Ω | ¬ Function.Injective (fun i => pairKey X B ω i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hinj
    exact hω (rankPair_bijective_of_pairKey_injective hn X B ω hinj)
  have hRperm : P.real {ω : Ω | ¬ Function.Bijective (R ω)} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    exact le_trans (measureReal_mono hRbad_sub (measure_ne_top P _)) (le_of_eq hdistinct)
  have huniform := uniform_rank_of_marginal_symmetry hn R hRmeas hRperm hflag
  let k : ℕ := kConf M α
  have hk1 : 1 ≤ k := kConf_pos hα0 hα1
  have hk_le_succ : k ≤ M + 1 := kConf_le_succ hα0 hα1
  have hbadG : P.real Gᶜ = 0 := by
    have hset : Gᶜ = {ω : Ω | ¬ Function.Injective (fun i => pairKey X B ω i)} := by
      ext ω
      simp [G]
    rw [hset]
    exact hdistinct
  by_cases hk : k ≤ M
  · -- finite-threshold branch
    have hthr : ∀ ω : Ω,
        confThreshold M α (xcal ω)
          = ((sortedVals (xcal ω)).get
              ⟨k - 1, by rw [sortedVals_length]; omega⟩ : WithTop ℝ) := by
      intro ω
      unfold confThreshold
      rw [dite_eq_left hk, dite_eq_left hk1]
    have hrank_event_measure :
        P.real {ω : Ω | k ≤ (R ω 0).val}
          = ((M + 1 - k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      let Sub := {r : Fin n // k ≤ r.val}
      have hset : {ω : Ω | k ≤ (R ω 0).val}
          = ⋃ r : Sub, {ω : Ω | R ω 0 = r.val} := by
        ext ω
        constructor
        · intro h
          rw [Set.mem_iUnion]
          exact ⟨⟨R ω 0, h⟩, rfl⟩
        · intro h
          rw [Set.mem_iUnion] at h
          obtain ⟨r, hr⟩ := h
          simp only [Set.mem_ofPred_eq] at hr ⊢
          rw [hr]
          exact r.property
      have hdisjSub : Pairwise (Function.onFun Disjoint
          (fun r : Sub => {ω : Ω | R ω 0 = r.val})) := by
        intro a b hab
        change Disjoint {ω : Ω | R ω 0 = a.val} {ω : Ω | R ω 0 = b.val}
        rw [Set.disjoint_left]
        intro ω hωa hωb
        apply hab
        apply Subtype.ext
        exact hωa.symm.trans hωb
      have hmeasSub : ∀ r : Sub, MeasurableSet {ω : Ω | R ω 0 = r.val} := fun r =>
        (measurableSet_singleton r.val).preimage (hRmeas 0)
      have hmeasure_union := measureReal_iUnion_fintype (μ := P) hdisjSub hmeasSub
      rw [hset, hmeasure_union]
      have hsum_terms :
          (∑ r : Sub, P.real {ω : Ω | R ω 0 = r.val})
            = ∑ _r : Sub, (1 / ((n : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro r _
        exact huniform 0 r.val
      rw [hsum_terms, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcardSub : Fintype.card Sub = M + 1 - k := by
        dsimp [Sub]
        rw [Fintype.card_subtype]
        exact card_fin_ge (by omega)
      rw [hcardSub]
      dsimp [n]
      ring
    have hsubset : E ⊆ Gᶜ ∪ {ω : Ω | k ≤ (R ω 0).val} := by
      intro ω hω
      have hωE : (X ω 0 : WithTop ℝ) > confThreshold M α (xcal ω) := hω
      by_cases hG : ω ∈ G
      · right
        have hgtWith : ((sortedVals (xcal ω)).get
              ⟨k - 1, by rw [sortedVals_length]; omega⟩ : WithTop ℝ) < (X ω 0 : WithTop ℝ) := by
          simpa [hthr ω] using hωE
        have hgt : (sortedVals (xcal ω)).get
              ⟨k - 1, by rw [sortedVals_length]; omega⟩ < X ω 0 :=
          WithTop.coe_lt_coe.mp hgtWith
        have hcard := orderStat_card_ge (xcal ω) hk1 hk hgt
        have hsub_filter :
            (Finset.univ.filter (fun j : Fin M => xcal ω j < X ω 0)).image Fin.succ
              ⊆ (Finset.univ.filter (fun i : Fin n =>
                  pairKey X B ω i < pairKey X B ω 0)) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨j, hj, rfl⟩ := hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          unfold pairKey
          rw [Prod.Lex.toLex_lt_toLex]
          left
          simpa [xcal] using hj
        have hcard_le :
            (Finset.univ.filter (fun j : Fin M => xcal ω j < X ω 0)).card
              ≤ (Finset.univ.filter (fun i : Fin n =>
                  pairKey X B ω i < pairKey X B ω 0)).card := by
          calc
            (Finset.univ.filter (fun j : Fin M => xcal ω j < X ω 0)).card
                = ((Finset.univ.filter
                    (fun j : Fin M => xcal ω j < X ω 0)).image Fin.succ).card :=
                  (Finset.card_image_of_injective _ (Fin.succ_injective M)).symm
            _ ≤ (Finset.univ.filter (fun i : Fin n =>
                  pairKey X B ω i < pairKey X B ω 0)).card :=
                Finset.card_le_card hsub_filter
        have hrank_ge : k ≤ (R ω 0).val := by
          have hval : (R ω 0).val = (Finset.univ.filter (fun i : Fin n =>
              pairKey X B ω i < pairKey X B ω 0)).card := by
            simp [R, rankPair_val, orderRankCount]
          rw [hval]
          exact le_trans hcard hcard_le
        exact hrank_ge
      · left
        simpa [G] using hG
    have hE_bound : P.real E ≤ P.real (Gᶜ ∪ {ω : Ω | k ≤ (R ω 0).val}) :=
      measureReal_mono hsubset (measure_ne_top P _)
    have hunion_le : P.real (Gᶜ ∪ {ω : Ω | k ≤ (R ω 0).val})
        ≤ P.real Gᶜ + P.real {ω : Ω | k ≤ (R ω 0).val} :=
      measureReal_union_le _ _
    have halg := conformal_type_one_algebra (M := M) (α := α) hα0
    have hfinal : P.real E ≤ α := by
      have : P.real (Gᶜ ∪ {ω : Ω | k ≤ (R ω 0).val})
          ≤ ((M + 1 - k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [← hrank_event_measure]
        calc
          P.real (Gᶜ ∪ {ω : Ω | k ≤ (R ω 0).val})
              ≤ P.real Gᶜ + P.real {ω : Ω | k ≤ (R ω 0).val} := hunion_le
          _ = P.real {ω : Ω | k ≤ (R ω 0).val} := by rw [hbadG, zero_add]
      linarith [le_trans hE_bound this, halg]
    exact hfinal
  · -- +infinity branch
    have hthr_top : ∀ ω : Ω, confThreshold M α (xcal ω) = ⊤ := by
      intro ω
      unfold confThreshold
      rw [dite_eq_right hk]
    have hEempty : E = ∅ := by
      ext ω
      simp [E, hthr_top ω]
    have hzero : P.real E = 0 := by simp [hEempty]
    linarith [hα0]


/-! ### Part 3.6: The `M = 1`, `α = 0.1` counterexample -/

lemma kConf_one_tenth : kConf 1 (1 / 10) = 2 := by
  unfold kConf
  have hce : ⌈(1 - (1 / 10 : ℝ)) * ((1 : ℕ) + 1 : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)]
    norm_num
  simpa using hce

lemma confThreshold_one_tenth_eq_top (x : Fin 1 → ℝ) :
    confThreshold 1 (1 / 10) x = ⊤ := by
  unfold confThreshold
  exact dite_eq_right (by rw [kConf_one_tenth]; norm_num)

/-- With `M = 1` and `α = 0.1`, `k = 2 > M`; the `+∞` convention makes the
rejection event empty and Type-I error zero. -/
theorem small_alpha_M1_top_convention
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin 2 → ℝ) :
    P.real {ω : Ω | (X ω 0 : WithTop ℝ) >
      confThreshold 1 (1 / 10) (fun j : Fin 1 => X ω (Fin.succ j))} = 0 := by
  have hEempty : {ω : Ω | (X ω 0 : WithTop ℝ) >
      confThreshold 1 (1 / 10) (fun j : Fin 1 => X ω (Fin.succ j))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [confThreshold_one_tenth_eq_top]
    exact le_top
  rw [hEempty]
  simp


/-- With `M = 1`, `α = 0.1`, ignoring the `+\infty` convention and thresholding at
the raw maximum calibration value gives rejection probability `1/2 > 1/10` for
any exchangeable continuous pair. -/
theorem small_alpha_M1_naive_max_rejection_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X B : Ω → Fin 2 → ℝ)
    (hXmeas : ∀ i, Measurable fun ω => X ω i)
    (hBmeas : ∀ i, Measurable fun ω => B ω i)
    (act : Equiv.Perm (Fin 2) → Ω → Ω)
    (hact_meas : ∀ σ, Measurable (act σ))
    (hact_pres : ∀ σ, P.map (act σ) = P)
    (hXact : ∀ σ ω i, X (act σ ω) i = X ω (σ i))
    (hBact : ∀ σ ω i, B (act σ ω) i = B ω (σ i))
    (htie : P.real {ω : Ω | X ω 0 = X ω 1} = 0) :
    P.real {ω : Ω | X ω 0 > X ω 1} = 1 / 2 := by
  classical
  have hn2 : 0 < 2 := by norm_num
  let R : Ω → Fin 2 → Fin 2 := fun ω i => rankPair hn2 X B ω i
  have hRmeas : ∀ i, Measurable fun ω : Ω => R ω i :=
    fun i => measurable_rankPair_apply hn2 hXmeas hBmeas i
  have hflag : ∀ (σ : Equiv.Perm (Fin 2)) (i r : Fin 2),
      P.real {ω : Ω | R ω (σ i) = r} = P.real {ω : Ω | R ω i = r} := by
    intro σ i r
    exact rankPair_marginal_symmetry hn2 X B hXmeas hBmeas act hact_meas hact_pres
      hXact hBact σ i r
  have hdistinct : P.real {ω : Ω | ¬ Function.Injective (fun i => pairKey X B ω i)} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (le_of_eq htie)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have heq : pairKey X B ω (0 : Fin 2) = pairKey X B ω (1 : Fin 2) := by
      by_contra hne
      apply hω
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hpair : (X ω (0 : Fin 2), B ω (0 : Fin 2))
        = (X ω (1 : Fin 2), B ω (1 : Fin 2)) := by
      have := toLex_inj.mp heq
      simpa [pairKey] using this
    exact congrArg Prod.fst hpair
  have hRbad_sub : {ω : Ω | ¬ Function.Bijective (R ω)} ⊆
      {ω : Ω | ¬ Function.Injective (fun i => pairKey X B ω i)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hinj
    exact hω (rankPair_bijective_of_pairKey_injective hn2 X B ω hinj)
  have hRperm : P.real {ω : Ω | ¬ Function.Bijective (R ω)} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    exact le_trans (measureReal_mono hRbad_sub (measure_ne_top P _)) (le_of_eq hdistinct)
  have huniform := uniform_rank_of_marginal_symmetry hn2 R hRmeas hRperm hflag
  have hR1 : P.real {ω : Ω | R ω 0 = (1 : Fin 2)} = 1 / 2 := by
    have h := huniform 0 (1 : Fin 2)
    simpa using h
  -- inclusion {X0 > X1} ⊆ {rank0 = 1}
  have hsub1 : {ω : Ω | X ω 0 > X ω 1} ⊆ {ω : Ω | R ω 0 = (1 : Fin 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hkey1 : pairKey X B ω (1 : Fin 2) < pairKey X B ω 0 := by
      unfold pairKey
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by simpa using hω)
    have hfilter : (Finset.univ.filter
        (fun j : Fin 2 => pairKey X B ω j < pairKey X B ω 0)) = {1} := by
      ext j
      fin_cases j
      · simp [lt_irrefl]
      · simp [hkey1]
    have hval : (R ω 0).val = 1 := by
      change (orderRankCount (fun j => pairKey X B ω j) 0) = 1
      unfold orderRankCount
      rw [hfilter]
      simp
    exact Fin.ext (by simpa using hval)
  -- reverse inclusion up to ties
  have hsub2 : {ω : Ω | R ω 0 = (1 : Fin 2)} ⊆
      {ω : Ω | X ω 0 > X ω 1} ∪ {ω : Ω | X ω 0 = X ω 1} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_cases hlt : X ω 0 < X ω 1
    · left
      exfalso
      have hnot : ¬ X ω 1 < X ω 0 := not_lt.mpr (le_of_lt hlt)
      have hne : ¬ X ω 1 = X ω 0 := by linarith
      have hfilter : (Finset.univ.filter
          (fun j : Fin 2 => pairKey X B ω j < pairKey X B ω 0)) = ∅ := by
        ext j
        fin_cases j
        · simp [lt_irrefl]
        · simp [pairKey, Prod.Lex.toLex_lt_toLex, hlt, hnot, hne]
      have hval : (R ω 0).val = 0 := by
        change (orderRankCount (fun j => pairKey X B ω j) 0) = 0
        unfold orderRankCount
        rw [hfilter]
        simp
      have : (1 : Fin 2).val = (R ω 0).val := by rw [hω]
      simp [hval] at this
    · by_cases heq : X ω 0 = X ω 1
      · right; exact heq
      · left
        have hle : X ω 1 ≤ X ω 0 := le_of_not_gt hlt
        exact lt_of_le_of_ne hle (by intro h; exact heq h.symm)
  have h1 : P.real {ω : Ω | X ω 0 > X ω 1} ≤ 1 / 2 := by
    rw [← hR1]
    exact measureReal_mono hsub1 (measure_ne_top P _)
  have h2 : 1 / 2 ≤ P.real {ω : Ω | X ω 0 > X ω 1} := by
    rw [← hR1]
    have hmono : P.real {ω : Ω | R ω 0 = (1 : Fin 2)}
        ≤ P.real ({ω : Ω | X ω 0 > X ω 1} ∪ {ω : Ω | X ω 0 = X ω 1}) :=
      measureReal_mono hsub2 (measure_ne_top P _)
    have hunion := measureReal_union_le (μ := P)
      {ω : Ω | X ω 0 > X ω 1} {ω : Ω | X ω 0 = X ω 1}
    linarith
  linarith


end

end LeanProofs.Prop1
