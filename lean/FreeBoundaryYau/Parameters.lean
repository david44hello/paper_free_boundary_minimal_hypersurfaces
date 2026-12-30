-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Admissible parameters

The exceptional set of Section 3 is countable, and there are admissible parameters `c` that decrease
to zero (first lines of Theorem 3.1).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace FreeBoundaryYau

private theorem countable_disjoint_positive {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F : ι → Set X)
    (hF : ∀ i, MeasurableSet (F i))
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    {i | μ (F i) ≠ 0}.Countable := by
  classical
  have hbound : (∑' i, μ (F i)) ≤ μ univ := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hu : μ (⋃ i : ↥s, F i.val) = ∑' i : ↥s, μ (F i.val) := by
      apply measure_iUnion
      · intro i j hij
        exact hd i.val j.val (fun h => hij (Subtype.ext h))
      · intro i
        exact hF i.val
    rw [tsum_fintype] at hu
    calc
      (∑ i ∈ s, μ (F i)) = ∑ i : ↥s, μ (F i.val) :=
        (Finset.sum_attach s (fun i => μ (F i))).symm
      _ = μ (⋃ i : ↥s, F i.val) := hu.symm
      _ ≤ μ univ := measure_mono (subset_univ _)
  have ht : (∑' i, μ (F i)) ≠ ⊤ :=
    (lt_of_le_of_lt hbound (measure_lt_top μ _)).ne
  have hs : Summable (fun i => (μ (F i)).toReal) :=
    ENNReal.summable_toReal ht
  refine hs.countable_support.mono ?_
  intro i hi
  change (μ (F i)).toReal ≠ 0
  exact (ENNReal.toReal_pos hi (measure_ne_top μ _)).ne'

/-- **The exceptional set is countable.**  Let `H` be a measurable function on a space of finite
measure, for example the mean curvature of the boundary.  For all but countably many `c` the set where
`H` takes one of finitely many nonzero multiples of `c` has measure zero. -/
theorem countable_exceptional {X κ : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {H : X → ℝ} (hH : Measurable H) [Finite κ] {a : κ → ℝ} (ha : ∀ i, a i ≠ 0) :
    {c : ℝ | μ {x | ∃ i, H x = a i * c} ≠ 0}.Countable := by
  classical
  have hcount (i : κ) :
      {c : ℝ | μ {x | H x = a i * c} ≠ 0}.Countable := by
    refine countable_disjoint_positive μ (fun c : ℝ => {x | H x = a i * c}) ?_ ?_
    · intro c
      exact hH (measurableSet_singleton (a i * c))
    · intro c d hcd
      refine Set.disjoint_left.2 ?_
      intro x hxc hxd
      change H x = a i * c at hxc
      change H x = a i * d at hxd
      exact hcd (mul_left_cancel₀ (ha i) (hxc.symm.trans hxd))
  refine (Set.countable_iUnion hcount).mono ?_
  intro c hc
  by_contra hout
  apply hc
  have hzero : ∀ i, μ {x | H x = a i * c} = 0 := by
    intro i
    by_contra hn
    exact hout (mem_iUnion.2 ⟨i, hn⟩)
  have heq : {x | ∃ i, H x = a i * c} = ⋃ i, {x | H x = a i * c} := by
    ext x
    simp
  rw [heq]
  exact measure_iUnion_null hzero

private theorem countable_antitone_discontinuities {D : Set ℝ} {v : ℝ → ℝ}
    (hv : AntitoneOn v D) :
    {x ∈ D | ¬ ContinuousWithinAt v D x}.Countable := by
  classical
  let A (q : ℚ) := {x ∈ D | (q : ℝ) < v x ∧
    ¬ (∀ᶠ y in 𝓝[D] x, (q : ℝ) < v y)}
  let B (q : ℚ) := {x ∈ D | v x < (q : ℝ) ∧
    ¬ (∀ᶠ y in 𝓝[D] x, v y < (q : ℝ))}
  have hA (q : ℚ) : (A q).Countable := by
    have aux : ∀ x ∈ A q, ∀ y ∈ A q, y ≤ x := by
      intro x hx y hy
      refine le_of_not_gt fun hxy => hx.2.2 ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)] with z hz hzy
      exact lt_of_lt_of_le hy.2.1 (hv hz hy.1 (le_of_lt hzy))
    have hsub : (A q).Subsingleton := by
      intro x hx y hy
      exact le_antisymm (aux y hy x hx) (aux x hx y hy)
    exact hsub.countable
  have hB (q : ℚ) : (B q).Countable := by
    have aux : ∀ x ∈ B q, ∀ y ∈ B q, x ≤ y := by
      intro x hx y hy
      refine le_of_not_gt fun hyx => hx.2.2 ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyx)] with z hz hyz
      exact lt_of_le_of_lt (hv hy.1 hz (le_of_lt hyz)) hy.2.1
    have hsub : (B q).Subsingleton := by
      intro x hx y hy
      exact le_antisymm (aux x hx y hy) (aux y hy x hx)
    exact hsub.countable
  refine ((Set.countable_iUnion hA).union (Set.countable_iUnion hB)).mono ?_
  intro x hx
  by_contra hout
  apply hx.2
  change Tendsto v (𝓝[D] x) (𝓝 (v x))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨q, haq, hqx⟩ := exists_rat_btwn ha
    have he : ∀ᶠ y in 𝓝[D] x, (q : ℝ) < v y := by
      by_contra hn
      apply hout
      exact Or.inl (mem_iUnion.2 ⟨q, hx.1, hqx, hn⟩)
    exact he.mono fun _ hy => lt_trans haq hy
  · intro b hb
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hb
    have he : ∀ᶠ y in 𝓝[D] x, v y < (q : ℝ) := by
      by_contra hn
      apply hout
      exact Or.inr (mem_iUnion.2 ⟨q, hx.1, hxq, hn⟩)
    exact he.mono fun _ hy => lt_trans hy hqb

private theorem exists_outside_countable {S : Set ℝ} (hS : S.Countable)
    {a b : ℝ} (hab : a < b) :
    ∃ x, x ∈ Ioo a b ∧ x ∉ S := by
  classical
  by_contra h
  have hin : Ioo a b ⊆ S := by
    intro x hx
    by_contra hout
    exact h ⟨x, hx, hout⟩
  have hzero : volume (Ioo a b) = 0 :=
    measure_mono_null hin (hS.measure_zero volume)
  rw [Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hzero

private theorem sequence_avoiding_countable {S : Set ℝ} (hS : S.Countable)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c : ℕ → ℝ, StrictAnti c ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ k, c k ∈ Ioo 0 c₀ ∧ c k ∉ S := by
  classical
  let b (k : ℕ) : ℝ := c₀ / ((k : ℝ) + 1)
  have hbpos (k : ℕ) : 0 < b k := by
    exact div_pos hc₀ (by positivity)
  have hbanti : StrictAnti b := by
    intro i j hij
    change c₀ / ((j : ℝ) + 1) < c₀ / ((i : ℝ) + 1)
    apply div_lt_div_of_pos_left hc₀ (by positivity)
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  have hblim : Tendsto b atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => c₀ * (1 / ((k : ℝ) + 1)))
        atTop (𝓝 (c₀ * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [b, ← mul_div_assoc, mul_one, mul_zero] using h
  have hchoose (k : ℕ) :
      ∃ x, x ∈ Ioo (b (k + 1)) (b k) ∧ x ∉ S :=
    exists_outside_countable hS (hbanti (Nat.lt_succ_self k))
  choose c hc using hchoose
  have hpos (k : ℕ) : 0 < c k :=
    lt_trans (hbpos (k + 1)) (hc k).1.1
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i j hij
    have hle : b j ≤ b (i + 1) :=
      hbanti.antitone (Nat.succ_le_of_lt hij)
    exact lt_trans (hc j).1.2 (lt_of_le_of_lt hle (hc i).1.1)
  · exact squeeze_zero (fun k => (hpos k).le)
      (fun k => (hc k).1.2.le) hblim
  · intro k
    have htop : b k ≤ c₀ := by
      simpa [b] using hbanti.antitone (Nat.zero_le k)
    exact ⟨⟨hpos k, lt_of_lt_of_le (hc k).1.2 htop⟩, (hc k).2⟩

/-- **Admissible parameters decrease to zero.**  Let `μ` be a finite measure and `H` a measurable function.  Let `D`
be the set of the parameters in `(0, c₀)` outside the exceptional set
`{c | μ {H = ± c or H = - c / (8 m)} ≠ 0}`, `m > 0`, and let the volume function `v` be nonincreasing on `D`.
Then some sequence in `D` decreases strictly to zero, and at its members `v` is continuous along `D`. -/
theorem exists_admissible_sequence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {H : X → ℝ} (hH : Measurable H) {m c₀ : ℝ} (hm : 0 < m) (hc₀ : 0 < c₀)
    {D : Set ℝ} (hD : D = {c ∈ Ioo 0 c₀ | μ {x | H x = c ∨ H x = -c ∨ H x = -(c / (8 * m))} = 0})
    {v : ℝ → ℝ} (hv : AntitoneOn v D) :
    ∃ c : ℕ → ℝ, StrictAnti c ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ k, c k ∈ D ∧ ContinuousWithinAt v D (c k) := by
  classical
  let a : Option Bool → ℝ := fun i =>
    match i with
    | none => 1
    | some false => -1
    | some true => -(1 / (8 * m))
  have ha (i : Option Bool) : a i ≠ 0 := by
    cases i with
    | none => exact one_ne_zero
    | some t =>
      cases t with
      | false => exact neg_ne_zero.mpr one_ne_zero
      | true =>
        exact neg_ne_zero.mpr
          (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hm.ne'))
  let E := {c : ℝ | μ {x | ∃ i, H x = a i * c} ≠ 0}
  let J := {c ∈ D | ¬ ContinuousWithinAt v D c}
  have hE : E.Countable := countable_exceptional μ hH ha
  have hJ : J.Countable := countable_antitone_discontinuities hv
  obtain ⟨c, hanti, hlim, hc⟩ :=
    sequence_avoiding_countable (hE.union hJ) hc₀
  refine ⟨c, hanti, hlim, ?_⟩
  intro k
  have hnotE : c k ∉ E := fun h => (hc k).2 (Or.inl h)
  have hnotJ : c k ∉ J := fun h => (hc k).2 (Or.inr h)
  have hnull : μ {x | ∃ i, H x = a i * c k} = 0 := by
    by_contra hn
    exact hnotE hn
  have hmem : c k ∈ D := by
    rw [hD]
    refine ⟨(hc k).1, measure_mono_null ?_ hnull⟩
    rintro x (hx | hx | hx)
    · refine ⟨none, ?_⟩
      change H x = 1 * c k
      rw [one_mul]
      exact hx
    · refine ⟨some false, ?_⟩
      change H x = -1 * c k
      rw [neg_one_mul]
      exact hx
    · refine ⟨some true, ?_⟩
      change H x = -(1 / (8 * m)) * c k
      rw [hx, neg_mul, div_mul_eq_mul_div, one_mul]
  refine ⟨hmem, ?_⟩
  by_contra hn
  exact hnotJ ⟨hmem, hn⟩

end FreeBoundaryYau
