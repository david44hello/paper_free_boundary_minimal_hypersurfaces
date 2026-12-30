-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.ChartSign
public import FreeBoundaryYau.OrientedEdge

/-!
# The regular part of a wall is two-sided near every point

This is the local statement in Step 1 of the proof of Theorem 2.1 and in Lemma 2.4.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

section Glue

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_oriented_side [NeZero n] {S : Set M} {x : M}
    {s : Euc (n + 1) → ℤˣ} {V V' : Set M} {ν ν' : Field n M}
    (hν : IsOriented S x s V ν) (hν' : IsOriented S x s V' ν')
    {q : M} (hq : q ∈ S) (hqV : q ∈ V) (hqV' : q ∈ V')
    (hside : q ∉ (𝓡∂ (n + 1)).boundary M ∨
      q ∉ closure (S \ (𝓡∂ (n + 1)).boundary M)) :
    ν q = ν' q := by
  have hqSV : q ∈ S ∩ V := ⟨hq, hqV⟩
  have hqSV' : q ∈ S ∩ V' := ⟨hq, hqV'⟩
  have hi : q ∈ regInterior n S := by
    rcases hν.reg hqSV with hi | hb
    · exact hi
    · exfalso
      rcases hside with hn | hn
      · apply hn
        obtain ⟨F, B, W, _, h0, _, hF0, _, _, _, _, hbd⟩ := hb.2.1
        rw [← hF0]
        exact hbd 0 h0 rfl
      · exact hn (regBoundary_subset_closure (n := n) S hb)
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  have hnorm := hν.norm_eq q hqSV
  have hperp := hν.normal q hqSV
  rcases eq_or_eq_neg_of_normal
      (V := TangentSpace (𝓡∂ (n + 1)) q) (m := n)
      (P := tangentPlane n S q) (ν := ν q) (μ := ν' q)
      (finrank_tangentSpace (n := n) q) (finrank_tangentPlane hi)
      hnorm (hν'.norm_eq q hqSV') hperp (hν'.normal q hqSV') with he | he
  · exact he.symm
  · have hp := hν.side q hqSV hside
    have hp' := hν'.side q hqSV' hside
    rw [he] at hp'
    exact (hp.not_neg hp'
      (inside_or_inside_neg (hν.source hqV) hi hnorm hperp)).elim

/-- Two unit normals that point to the side `s = 1` agree. -/
theorem IsOriented.eq [NeZero n] {S : Set M} {x : M} {s : Euc (n + 1) → ℤˣ}
    {V V' : Set M} {ν ν' : Field n M} (hν : IsOriented S x s V ν)
    (hν' : IsOriented S x s V' ν') {q : M} (hq : q ∈ S) (hqV : q ∈ V) (hqV' : q ∈ V') : ν q = ν' q := by
  let T := S \ (𝓡∂ (n + 1)).boundary M
  by_cases hcl : q ∈ closure T
  · haveI : (𝓝[T] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hsrc := hν.source hqV
    have hc : ContinuousWithinAt (fun y => chartVec x y (ν y)) T q :=
      (continuousAt_chartVec (ν := ν) hsrc
        (hν.cont q ⟨hq, hqV⟩)).continuousWithinAt
    have hc' : ContinuousWithinAt (fun y => chartVec x y (ν' y)) T q :=
      (continuousAt_chartVec (ν := ν') hsrc
        (hν'.cont q ⟨hq, hqV'⟩)).continuousWithinAt
    have he : (fun y => chartVec x y (ν y)) =ᶠ[𝓝[T] q]
        (fun y => chartVec x y (ν' y)) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hν.isOpen.mem_nhds hqV),
        mem_nhdsWithin_of_mem_nhds (hν'.isOpen.mem_nhds hqV')] with y hy hyV hyV'
      have hyT : y ∈ S \ (𝓡∂ (n + 1)).boundary M := hy
      exact congrArg (chartVec (n := n) x y)
        (eq_of_oriented_side hν hν' hyT.1 hyV hyV' (Or.inl hyT.2))
    apply (chartVec_bijective hsrc).1
    exact tendsto_nhds_unique_of_eventuallyEq hc.tendsto hc'.tendsto he
  · exact eq_of_oriented_side hν hν' hq hqV hqV' (Or.inr hcl)

set_option backward.isDefEq.respectTransparency false in
/-- Local unit normals that point to the side `s = 1` fit together. -/
theorem exists_glued_normal [NeZero n] {S W : Set M} {x : M}
    {s : Euc (n + 1) → ℤˣ}
    (hcover : ∀ q ∈ reg n S ∩ W, ∃ (V : Set M) (μ : Field n M),
      q ∈ V ∧ IsOriented S x s V μ) :
    ∃ ν : Field n M,
      ContinuousOn (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n S ∩ W) ∧
      (∀ q ∈ reg n S ∩ W, ‖ν q‖ = 1 ∧ ∀ v ∈ tangentPlane n S q, inner ℝ (ν q) v = 0) ∧
      ∀ q ∈ reg n S ∩ W, ∀ (V : Set M) (μ : Field n M), q ∈ V → IsOriented S x s V μ → ν q = μ q := by
  classical
  have hchoose : ∀ y : M, ∃ v : TangentSpace (𝓡∂ (n + 1)) y,
      ∀ (V : Set M) (μ : Field n M), y ∈ reg n S ∩ W → y ∈ V →
        IsOriented S x s V μ → v = μ y := by
    intro y
    by_cases hy : y ∈ reg n S ∩ W
    · obtain ⟨V, μ, hyV, hμ⟩ := hcover y hy
      refine ⟨μ y, ?_⟩
      intro V' μ' _ hyV' hμ'
      exact hμ.eq hμ' (reg_subset (n := n) S hy.1) hyV hyV'
    · refine ⟨0, ?_⟩
      intro V μ hy' _ _
      exact (hy hy').elim
  choose ν hν using hchoose
  have hsec (V : Set M) (μ : Field n M) (hμ : IsOriented S x s V μ)
      (y : M) (hy : y ∈ reg n S ∩ W) (hyV : y ∈ V) :
      (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M) =
        (⟨y, μ y⟩ : TangentBundle (𝓡∂ (n + 1)) M) := by
    rw [hν y V μ hy hyV hμ]
  refine ⟨ν, ?_, ?_, fun q hq V μ hqV hμ => hν q V μ hq hqV hμ⟩
  · intro q hq
    obtain ⟨V, μ, hqV, hμ⟩ := hcover q hq
    have hqSV : q ∈ S ∩ V := ⟨reg_subset (n := n) S hq.1, hqV⟩
    have hc : ContinuousWithinAt
        (fun y => (⟨y, μ y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n S ∩ W) q :=
      (hμ.cont q hqSV).continuousWithinAt
    refine hc.congr_of_eventuallyEq ?_ (hsec V μ hμ q hq hqV)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hμ.isOpen.mem_nhds hqV)] with y hy hyV
    exact hsec V μ hμ y hy hyV
  · intro q hq
    obtain ⟨V, μ, hqV, hμ⟩ := hcover q hq
    have hqSV : q ∈ S ∩ V := ⟨reg_subset (n := n) S hq.1, hqV⟩
    rw [hν q V μ hq hqV hμ]
    exact ⟨hμ.norm_eq q hqSV, hμ.normal q hqSV⟩

end Glue

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **Two-sidedness near every point.**  Let `S` be closed, with a singular set of `(n - 1)`-dimensional measure zero.
Then every point of `M` has a neighborhood in which the regular part of `S`, which is minimal by definition, has a continuous unit normal. -/
theorem exists_local_normal {S : Set M} (hS : IsClosed S) (hsing : μH[(n : ℝ) - 1] (sing n S) = 0) (x : M) :
    ∃ (W : Set M) (ν : Field n M), IsOpen W ∧ x ∈ W ∧
      ContinuousOn (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n S ∩ W) ∧
      ∀ q ∈ reg n S ∩ W, ‖ν q‖ = 1 ∧ ∀ v ∈ tangentPlane n S q, inner ℝ (ν q) v = 0 := by
  obtain ⟨r, s, hs⟩ := exists_isChartSign hS hsing x
  let W : Set M := (extChartAt (𝓡∂ (n + 1)) x).source ∩
    (extChartAt (𝓡∂ (n + 1)) x) ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) x x) r
  have hW : IsOpen W := by
    unfold W
    apply isOpen_extChartAt_preimage'
    exact isOpen_ball
  have hxW : x ∈ W := by
    refine ⟨?_, mem_ball_self hs.pos⟩
    apply mem_extChartAt_source
  have hcover : ∀ q ∈ reg n S ∩ W, ∃ (V : Set M) (μ : Field n M),
      q ∈ V ∧ IsOriented S x s V μ := by
    intro q hq
    have hsrc : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source := hq.2.1
    have hball : extChartAt (𝓡∂ (n + 1)) x q ∈
        ball (extChartAt (𝓡∂ (n + 1)) x x) r := hq.2.2
    rcases hq.1 with hi | hb
    · exact hs.exists_oriented hi hsrc hball
    · exact hs.exists_oriented_edge hb hsrc hball
  obtain ⟨ν, hc, hn, -⟩ := exists_glued_normal hcover
  exact ⟨W, ν, hW, hxW, hc, hn⟩

open scoped NNReal in
open MeasureTheory.Measure in
/-- The singular set of a wall has `(n - 1)`-dimensional measure zero. -/
theorem IsWall.null_sing_pred {S : Set M} (hS : IsWall n S) :
    μH[(n : ℝ) - 1] (sing n S) = 0 := by
  by_cases hn : n < 7
  · rw [hS.empty_sing hn, measure_empty]
  · have hlt : n - 7 < n - 1 := by omega
    have hdim : dimH (sing n S) < (((n - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
      refine lt_of_le_of_lt hS.dim_sing ?_
      exact_mod_cast hlt
    have hm := hausdorffMeasure_of_dimH_lt hdim
    simpa only [NNReal.coe_natCast, Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_one] using hm

/-- The regular part of a wall is two-sided near every point. -/
theorem IsWall.exists_local_normal {S : Set M} (hS : IsWall n S) (x : M) :
    ∃ (W : Set M) (ν : Field n M), IsOpen W ∧ x ∈ W ∧
      ContinuousOn (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n S ∩ W) ∧
      ∀ q ∈ reg n S ∩ W, ‖ν q‖ = 1 ∧ ∀ v ∈ tangentPlane n S q, inner ℝ (ν q) v = 0 := by
  exact FreeBoundaryYau.exists_local_normal hS.isClosed hS.null_sing_pred x

end FreeBoundaryYau
