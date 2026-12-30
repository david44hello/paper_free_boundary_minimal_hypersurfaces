-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two steps of the interpolation of slices

The bisection of cells stops, and the cells can be ordered so that the mass stays below the larger one
of the two end values (Section 4.2).
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

/-- **The bisection of cells stops.**  A finite measure without atoms on a compact space gives small
mass to all sets of small diameter. -/
theorem exists_diam_measure_le {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] {β : ENNReal} (hβ : 0 < β) :
    ∃ h : ℝ, 0 < h ∧ ∀ s : Set X, Metric.diam s ≤ h → μ s ≤ β := by
  classical
  have hsmall (x : X) : ∃ U : Set X, {x} ⊆ U ∧ IsOpen U ∧ μ U < β := by
    apply Set.exists_isOpen_lt_of_lt
    have hx : μ {x} = 0 := by
      obtain ⟨h⟩ := (inferInstance : NullSingletonClass μ)
      apply h
    rw [hx]
    exact hβ
  let U (x : X) := (hsmall x).choose
  have hU (x : X) : {x} ⊆ U x ∧ IsOpen (U x) ∧ μ (U x) < β :=
    (hsmall x).choose_spec
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, (hU x).1 (mem_singleton x)⟩
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ (fun x => (hU x).2.1) hcover
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  obtain ⟨i, hi⟩ := hball x (mem_univ x)
  have hb : Bornology.IsBounded s :=
    isCompact_univ.isBounded.subset (subset_univ s)
  refine (measure_mono ?_).trans (hU i).2.2.le
  intro y hy
  apply hi
  apply Metric.mem_ball.mpr
  exact lt_of_le_of_lt ((Metric.dist_le_diam_of_mem hb hy hx).trans hs) (half_lt_self hδ)

/-- **The order of the cells.**  The masses `a i` in the cells are replaced one after the other by `b i`.  In some
order the total mass never exceeds the larger one of the first and the last total mass.  The proof takes first
the cells with `b i ≤ a i` and then the others. -/
theorem exists_order_of_cells {N : ℕ} (a b : Fin N → ℝ) :
    ∃ e : Equiv.Perm (Fin N), ∀ k : ℕ,
      ∑ i : Fin N, (if (i : ℕ) < k then b (e i) else a (e i)) ≤ max (∑ i, a i) (∑ i, b i) := by
  classical
  let d : Fin N → ℝ := fun i => b i - a i
  let e : Equiv.Perm (Fin N) := Tuple.sort d
  have he : Monotone (d ∘ e) := Tuple.monotone_sort d
  refine ⟨e, ?_⟩
  intro k
  by_cases hk : ∀ i : Fin N, (i : ℕ) < k → b (e i) ≤ a (e i)
  · calc
      _ ≤ ∑ i : Fin N, a (e i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : (i : ℕ) < k
        · rw [if_pos hi]
          exact hk i hi
        · rw [if_neg hi]
      _ = ∑ i : Fin N, a i := Equiv.sum_comp e a
      _ ≤ _ := le_max_left _ _
  · have htail (j : Fin N) (hj : ¬ (j : ℕ) < k) : a (e j) ≤ b (e j) := by
      apply le_of_not_gt
      intro hbad
      apply hk
      intro i hi
      have hij : i ≤ j := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_of_not_lt hj)
      have hd : b (e i) - a (e i) ≤ b (e j) - a (e j) := he hij
      exact sub_nonpos.mp (hd.trans (sub_nonpos.mpr hbad.le))
    calc
      _ ≤ ∑ i : Fin N, b (e i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : (i : ℕ) < k
        · rw [if_pos hi]
        · rw [if_neg hi]
          exact htail i hi
      _ = ∑ i : Fin N, b i := Equiv.sum_comp e b
      _ ≤ _ := le_max_right _ _

end FreeBoundaryYau
