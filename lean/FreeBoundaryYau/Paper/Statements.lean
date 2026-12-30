-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.EndOfProof
public import FreeBoundaryYau.Corollary
public import FreeBoundaryYau.LowerEstimate

/-!
# Theorem 1.1: statement and last step

`InfinitelyManyWalls` is the conclusion of Theorem 1.1.  The theorem
`infinitelyManyWalls_of_coreWithWidths` proves the last step of the paper's argument.  Its hypothesis
collects what Sections 2 to 5 of the paper derive from finiteness of the set of walls.  These are
steps of the paper itself and they are not proved here.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

section

variable (n : ℕ) [NeZero n] (M : Type*) [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

variable {n M} in
/-- The data of Sections 2 to 5 contradict each other. -/
theorem CoreWithWidths.false (D : CoreWithWidths n M) : False :=
  no_finite_core D.wall (fun i => (μHE[n] (D.wall i)).toReal) (fun i => sidedness n (D.wall i))
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) D.ε₀_pos D.a₀_pos D.meet D.area_lt D.A D.b D.b_zero
    D.A_mem
    (fun k => lower_estimate (D.b_zero k) (D.regions k)) D.growth D.realize

end

universe u

/-- **Last step of the proof of Theorem 1.1.**  Let `M` be compact of dimension `n + 1 ≥ 8`.  Suppose
that finiteness of the set of walls of `M` yields a compact manifold `N`, in the paper a finite cover of `M`,
with a core and widths as in Sections 2 to 5 (`CoreWithWidths`).  Then `M` contains infinitely many walls. -/
theorem infinitelyManyWalls_of_coreWithWidths (n : ℕ) [NeZero n] (_hn : 7 ≤ n) (M : Type u)
    [EMetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]
    (hcore : {S : Set M | IsWall n S}.Finite →
      ∃ (N : Type u) (_ : EMetricSpace N) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) N)
        (_ : RiemannianBundle (fun x : N => TangentSpace (𝓡∂ (n + 1)) x))
        (_ : IsManifold (𝓡∂ (n + 1)) ∞ N)
        (_ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
          (fun x : N => TangentSpace (𝓡∂ (n + 1)) x))
        (_ : IsRiemannianManifold (𝓡∂ (n + 1)) N)
        (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : CompactSpace N),
        Nonempty (CoreWithWidths n N)) :
    InfinitelyManyWalls n M := by
  intro hfin
  obtain ⟨N, _, _, _, _, _, _, _, _, _, ⟨D⟩⟩ := hcore hfin
  exact D.false

/-- **Corollary 1.2.**  Assume the cited barrier `DistanceBarrier`.  Let `M` be compact and connected of
dimension `n + 1 ≥ 8`, with nonempty boundary, nonnegative Ricci curvature and strictly mean convex boundary.
Then every wall has a nonempty free boundary and no interior touching point.  If `M` contains infinitely many
walls, as Theorem 1.1 asserts, then it contains infinitely many walls of this kind. -/
theorem corollary_1_2 (n : ℕ) [NeZero n] (M : Type u) [EMetricSpace M] [CompactSpace M]
    [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]
    (hn : 7 ≤ n) (hbd : ((𝓡∂ (n + 1)).boundary M).Nonempty)
    (hbar : DistanceBarrier n M) (hric : RicciNonneg n M)
    (hconv : StrictlyMeanConvexBoundary n M) :
    (∀ S : Set M, IsWall n S → touch n S = ∅ ∧ (freeBoundary n S).Nonempty) ∧
      (InfinitelyManyWalls n M →
        {S : Set M | IsWall n S ∧ touch n S = ∅ ∧ (freeBoundary n S).Nonempty}.Infinite) := by
  have h : ∀ S : Set M, IsWall n S → touch n S = ∅ ∧ (freeBoundary n S).Nonempty := fun S hS =>
    ⟨touch_eq_empty n hn hconv hS, freeBoundary_nonempty n hbd hn hbar hric hconv hS⟩
  exact ⟨h, fun hinf => hinf.mono fun S hS => ⟨hS, h S hS⟩⟩

end FreeBoundaryYau
