-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum

/-!
# Finite covers of compact null sets
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace FreeBoundaryYau

private theorem exists_positive_budget {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧
      ∀ t : Finset ℕ, ∑ i ∈ t, ε i ≤ δ := by
  let a : ℕ → ℝ := fun i => δ * (1 / 2 : ℝ) ^ i
  let ε : ℕ → ℝ := fun i => a i - a (i + 1)
  have ha (i : ℕ) : 0 < a i := by
    exact mul_pos hδ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i)
  have he (i : ℕ) : 0 < ε i := by
    have hnext : a (i + 1) = a i * (1 / 2 : ℝ) := by
      simp only [a, pow_succ, mul_assoc]
    change 0 < a i - a (i + 1)
    rw [hnext]
    exact sub_pos.mpr (mul_lt_of_lt_one_right (ha i) (by norm_num))
  have htel (m : ℕ) : ∑ i ∈ Finset.range m, ε i = δ - a m := by
    induction m with
    | zero => simp [a]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact sub_add_sub_cancel δ (a m) (a (m + 1))
  refine ⟨ε, he, ?_⟩
  intro t
  let N := t.sup id + 1
  have ht : t ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    ∑ i ∈ t, ε i ≤ ∑ i ∈ Finset.range N, ε i :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (he i).le)
    _ = δ - a N := htel N
    _ ≤ δ := sub_le_self _ (ha N).le

private theorem exists_larger_radius (a : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, a < r ∧ r ^ d < a ^ d + ε := by
  have hc : Continuous (fun r : ℝ => r ^ d) := continuous_id.pow d
  have ht : Tendsto (fun r : ℝ => r ^ d) (𝓝[>] a) (𝓝 (a ^ d)) :=
    hc.continuousWithinAt
  have hgt : ∀ᶠ r in 𝓝[>] a, a < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r in 𝓝[>] a, r ^ d < a ^ d + ε :=
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  exact (hgt.and hlt).exists

private theorem exists_small_diameter_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {d : ℕ} (hd : d ≠ 0) (h0 : μH[d] K = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ → Set X, (K ⊆ ⋃ i, T i) ∧
      (∀ i, ediam (T i) ≠ ∞) ∧
      ∀ t : Finset ℕ, ∑ i ∈ t, (ediam (T i)).toReal ^ d < ε := by
  rw [MeasureTheory.Measure.hausdorffMeasure_apply] at h0
  have h1 := iSup_le_iff.mp h0.le (1 : ℝ≥0∞)
  have h2 := iSup_le_iff.mp h1 zero_lt_one
  have hsmall := lt_of_le_of_lt h2 (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨T, hT⟩ := iInf_lt_iff.mp hsmall
  obtain ⟨hcover, hT⟩ := iInf_lt_iff.mp hT
  obtain ⟨hdiam, hsum⟩ := iInf_lt_iff.mp hT
  have hfin (i : ℕ) : ediam (T i) ≠ ∞ :=
    (lt_of_le_of_lt (hdiam i) ENNReal.one_lt_top).ne
  have hpow (i : ℕ) :
      (⨆ _ : (T i).Nonempty, ediam (T i) ^ d) = ediam (T i) ^ d := by
    rcases (T i).eq_empty_or_nonempty with he | hn
    · simp [he, zero_pow hd]
    · simp [hn]
  simp only [ENNReal.rpow_natCast, hpow] at hsum
  refine ⟨T, hcover, hfin, ?_⟩
  intro t
  have hs : (∑ i ∈ t, ediam (T i) ^ d) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt ?_ hsum
    apply ENNReal.sum_le_tsum
  have hfinpow : ∀ i ∈ t, ediam (T i) ^ d ≠ ∞ := by
    intro i hi
    have hle : ediam (T i) ^ d ≤ ∑ j ∈ t, ediam (T j) ^ d :=
      Finset.single_le_sum (f := fun j => ediam (T j) ^ d)
        (fun _ _ => bot_le) hi
    exact (hle.trans_lt (hs.trans ENNReal.ofReal_lt_top)).ne
  have hr := ENNReal.toReal_lt_of_lt_ofReal hs
  rw [ENNReal.toReal_sum hfinpow] at hr
  simpa only [ENNReal.toReal_pow] using hr

private theorem exists_finite_cover_nonempty
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {d : ℕ} (hd : d ≠ 0) (h0 : μH[d] K = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : Finset ℕ) (ξ : ℕ → X) (r : ℕ → ℝ), (∀ i ∈ t, ξ i ∈ K ∧ 0 < r i) ∧
      K ⊆ ⋃ i ∈ t, Metric.ball (ξ i) (r i) ∧ ∑ i ∈ t, r i ^ d < δ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hhalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨T, hcover, hfin, hsum⟩ :=
    exists_small_diameter_cover hd h0 hhalf
  obtain ⟨ε, hε, hεsum⟩ := exists_positive_budget hhalf
  have hcenter (i : ℕ) :
      ∃ x ∈ K, (T i ∩ K).Nonempty → x ∈ T i := by
    by_cases hi : (T i ∩ K).Nonempty
    · obtain ⟨x, hx, hxK⟩ := hi
      exact ⟨x, hxK, fun _ => hx⟩
    · exact ⟨x₀, hx₀, fun h => (hi h).elim⟩
  choose ξ hξK hξT using hcenter
  let D : ℕ → ℝ := fun i => (ediam (T i)).toReal
  choose r hr hrpow using fun i => exists_larger_radius (D i) d (hε i)
  have hrpos (i : ℕ) : 0 < r i :=
    lt_of_le_of_lt ENNReal.toReal_nonneg (hr i)
  have hballs : K ⊆ ⋃ i, Metric.ball (ξ i) (r i) := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover hy)
    refine mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
    have hxi : ξ i ∈ T i := hξT i ⟨y, hyi, hy⟩
    have hle : edist y (ξ i) ≤ ediam (T i) :=
      Metric.edist_le_ediam_of_mem hyi hxi
    have hreal := ENNReal.toReal_mono (hfin i) hle
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hreal
    exact lt_of_le_of_lt hreal (hr i)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun i => Metric.ball (ξ i) (r i)) (fun _ => Metric.isOpen_ball) hballs
  refine ⟨t, ξ, r, fun i _ => ⟨hξK i, hrpos i⟩, ht, ?_⟩
  calc
    ∑ i ∈ t, r i ^ d ≤ ∑ i ∈ t, (D i ^ d + ε i) :=
      Finset.sum_le_sum (fun i _ => (hrpow i).le)
    _ = (∑ i ∈ t, D i ^ d) + ∑ i ∈ t, ε i := Finset.sum_add_distrib
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le (hsum t) (hεsum t)
    _ = δ := add_halves δ

/-- A compact set of vanishing `d`-dimensional Hausdorff measure has finite covers by balls centered
on it for which the sum of the `d`-th powers of the radii is arbitrarily small. -/
theorem exists_finite_cover {X : Type*} [Nonempty X] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : Set X} (hK : IsCompact K) {d : ℕ} (hd : d ≠ 0) (h0 : μH[d] K = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (t : Finset ℕ) (ξ : ℕ → X) (r : ℕ → ℝ), (∀ i ∈ t, ξ i ∈ K ∧ 0 < r i) ∧
      K ⊆ ⋃ i ∈ t, Metric.ball (ξ i) (r i) ∧ ∑ i ∈ t, r i ^ d < δ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun _ => Classical.arbitrary X, fun _ => 1, by simp, empty_subset _, by simpa using hδ⟩
  · exact exists_finite_cover_nonempty hK hne hd h0 hδ

end FreeBoundaryYau
