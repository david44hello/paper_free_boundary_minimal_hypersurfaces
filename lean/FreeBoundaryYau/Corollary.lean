-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.SingularTouch

/-!
# Corollary 1.2

Under nonnegative Ricci curvature and strict mean convexity of the boundary every wall has a
nonempty free boundary and no interior touching point.

At a touching point the proof applies White's maximum principle to `∂M` itself, so it does not use
Lemma 2.2.  The second part uses the barrier `DistanceBarrier` as its only outside input.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

variable (n : ℕ) [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- A wall is stationary for all fields with compact support away from `∂M`. -/
theorem isStationaryIn_of_disjoint {S : Set M} (hS : IsWall n S) {W : Set M}
    (hdisj : Disjoint W ((𝓡∂ (n + 1)).boundary M)) : IsStationaryIn n S W := by
  rintro X hX ⟨C, hCW, -, h0⟩
  refine hS.stationary X hX fun y hy => ?_
  rw [h0 y fun h => disjoint_left.1 hdisj (hCW h) hy]
  rfl

/-- **Corollary 1.2, no interior touching.**  Let `M` be compact of dimension `n + 1 ≥ 8` with strictly mean
convex boundary.  Then no wall has an interior touching point.  This part uses no outside result. -/
theorem touch_eq_empty [CompactSpace M] [IsRiemannianManifold (𝓡∂ (n + 1)) M] (hn : 7 ≤ n)
    (hconv : StrictlyMeanConvexBoundary n M) {S : Set M} (hS : IsWall n S) : touch n S = ∅ :=
  eq_empty_of_forall_notMem fun _ hx =>
    notMem_boundary_of_notMem_freeBoundary hn hconv hS hx.1.1 hx.1.2 hx.2

/-- **A wall meets the boundary exactly in its free boundary**, as the abstract and the remark after
Corollary 1.2 say.  Let `M` be compact of dimension `n + 1 ≥ 8` with strictly mean convex boundary.  Then
`S ∩ ∂M` is the free boundary of the wall `S`, the closure of its regular boundary. -/
theorem inter_boundary_eq_freeBoundary [CompactSpace M] [IsRiemannianManifold (𝓡∂ (n + 1)) M] (hn : 7 ≤ n)
    (hconv : StrictlyMeanConvexBoundary n M) {S : Set M} (hS : IsWall n S) :
    S ∩ (𝓡∂ (n + 1)).boundary M = freeBoundary n S := by
  have hcl : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  refine Subset.antisymm ?_ (closure_minimal ?_ (hS.isClosed.inter hcl))
  · rintro x ⟨hxS, hxB⟩
    by_contra h
    have hx : x ∈ touch n S := ⟨⟨hxS, h⟩, hxB⟩
    rw [touch_eq_empty n hn hconv hS] at hx
    exact hx
  · rintro x ⟨hxS, ⟨F, B, W, _, h0, _, hF0, _, _, _, _, hB⟩, _⟩
    refine ⟨hxS, ?_⟩
    rw [← hF0]
    exact hB 0 h0 rfl

/-- **Corollary 1.2, nonempty free boundary.**  Let `M` be compact and connected of dimension `n + 1 ≥ 8`, with
nonempty strictly mean convex boundary and nonnegative Ricci curvature.  Assume the cited barrier
`DistanceBarrier`.  Then every wall has a nonempty free boundary. -/
theorem freeBoundary_nonempty [CompactSpace M] [ConnectedSpace M]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M]
    (hbd : ((𝓡∂ (n + 1)).boundary M).Nonempty) (hn : 7 ≤ n) (hbar : DistanceBarrier n M) (hric : RicciNonneg n M)
    (hconv : StrictlyMeanConvexBoundary n M) {S : Set M} (hS : IsWall n S) :
    (freeBoundary n S).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  -- the wall does not meet the boundary
  have hoff : ∀ x ∈ S, x ∉ (𝓡∂ (n + 1)).boundary M := by
    intro x hxS hxB
    have h : x ∈ touch n S := ⟨⟨hxS, by simp [hempty]⟩, hxB⟩
    rw [touch_eq_empty n hn hconv hS] at h
    exact h
  -- a point of the wall closest to the boundary
  obtain ⟨x, hxS, hmin⟩ := hS.isClosed.isCompact.exists_isMinOn hS.isConnected.nonempty
    (Metric.continuous_infEDist (s := (𝓡∂ (n + 1)).boundary M)).continuousOn
  obtain ⟨W, u, G, hW, hxW, hu, hG, hgrad, hux, huW, hneg⟩ :=
    hbar inferInstance hbd hric hconv x (hoff x hxS)
  have hcl : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hpos : 0 < u x := by
    have h1 : 0 < Metric.infEDist x ((𝓡∂ (n + 1)).boundary M) :=
      Metric.infEDist_pos_iff_notMem_closure.2 (by rw [hcl.closure_eq]; exact hoff x hxS)
    rw [hux] at h1
    exact ENNReal.ofReal_pos.1 h1
  set W' : Set M := W ∩ ((𝓡∂ (n + 1)).boundary M)ᶜ with hW'
  have hdisj : Disjoint W' (freeBoundary n S) := by simp [hempty]
  refine absurd (laplacian_nonneg hn hS (hW.inter hcl.isOpen_compl)
    (isStationaryIn_of_disjoint n hS (disjoint_compl_left.mono_left inter_subset_right))
    hdisj ⟨hxS, hxW, hoff x hxS⟩ (hu.mono inter_subset_left) (hG.mono inter_subset_left)
    (fun y hy => hgrad y hy.1) ?_) (not_le.2 hneg)
  intro y hy
  have h2 : ENNReal.ofReal (u x) ≤ ENNReal.ofReal (u y) :=
    hux ▸ (hmin hy.1).trans (huW y hy.2.1)
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 hpos)

end FreeBoundaryYau
