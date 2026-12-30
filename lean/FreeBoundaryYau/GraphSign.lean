-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Sheets
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The sign of a graph difference with few zeros

Proof of Lemma 2.3: if two graphs over a ball meet only over a set of `(n - 1)`-dimensional measure zero, then
one of them lies on one side of the other.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped MeasureTheory

namespace FreeBoundaryYau

/-- **A definite sign** (proof of Lemma 2.3).  Let `D` be a convex set with interior points in a space of
dimension `n ≥ 2`, for example a ball or a half ball, and let `u` be continuous on `D`.  If all zeros of `u` in
`D` lie in a set of `(n - 1)`-dimensional measure zero, then `u ≥ 0` on `D` or `u ≤ 0` on `D`. -/
theorem sign_of_zeros_subset_null {n : ℕ} (hn : 2 ≤ n) {D G : Set (EuclideanSpace ℝ (Fin n))}
    (hD : Convex ℝ D) (hint : (interior D).Nonempty) (hG : μH[(n : ℝ) - 1] G = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u D) (hz : ∀ y ∈ D, u y = 0 → y ∈ G) :
    (∀ y ∈ D, 0 ≤ u y) ∨ ∀ y ∈ D, u y ≤ 0 := by
  have hconn : IsPreconnected (D \ G) :=
    (isPathConnected_diff_of_null hn hD hint hG).isConnected.isPreconnected
  have hGn : μH[(n : ℝ)] G = 0 :=
    le_antisymm ((Measure.hausdorffMeasure_mono (by linarith) G).trans hG.le) bot_le
  have hvol : volume G = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.euclideanHausdorffMeasure_def,
      smul_apply, hGn, smul_zero]
  -- near every point of `D` there are points of `D \ G`
  have hdense : ∀ y ∈ D, ∀ V ∈ 𝓝[D] y, ∃ z ∈ V, z ∈ D \ G := by
    intro y hy V hV
    obtain ⟨O, hO, hyO, hOV⟩ := mem_nhdsWithin.1 hV
    have hycl : y ∈ closure (interior D) := by
      rw [hD.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hy
    have hne : (O ∩ interior D).Nonempty := mem_closure_iff.1 hycl O hO hyO
    have hpos : 0 < volume (O ∩ interior D) := (hO.inter isOpen_interior).measure_pos volume hne
    obtain ⟨z, hz1, hz2⟩ : ((O ∩ interior D) \ G).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
      exact hpos.ne' (measure_mono_null h hvol)
    exact ⟨z, hOV ⟨hz1.1, interior_subset hz1.2⟩, interior_subset hz1.2, hz2⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨a, haD, ha⟩, b, hbD, hb⟩ := hne
  obtain ⟨a', ha', haDG⟩ := hdense a haD _ ((hu a haD).eventually_lt_const ha)
  obtain ⟨b', hb', hbDG⟩ := hdense b hbD _ ((hu b hbD).eventually_const_lt hb)
  obtain ⟨z, hz1, hz2⟩ := hconn.intermediate_value haDG hbDG (hu.mono sdiff_subset)
    ⟨le_of_lt ha', le_of_lt hb'⟩
  exact hz1.2 (hz z hz1.1 hz2)

end FreeBoundaryYau
