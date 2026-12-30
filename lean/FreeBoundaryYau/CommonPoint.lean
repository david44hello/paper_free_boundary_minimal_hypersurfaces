-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.OneSide
public import FreeBoundaryYau.ExtendedSheet

/-!
# Two hypersurfaces that meet in a small set, at a common regular point

Proof of Lemma 2.3, up to the strong maximum principle: a common regular point is of the same kind for both hypersurfaces, and one of them
lies locally on one side of the other.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M] in
/-- A function in the chart that vanishes in the half space exactly on `S`, near a point of the regular boundary.  Its derivative
vanishes in a direction that points into the half space. -/
theorem exists_side_of_regBoundary [NeZero n] {S : Set M} {x : M} (hx : x ∈ regBoundary n S) :
    ∃ N ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x), ∃ f : Euc (n + 1) → ℝ, (∀ z ∈ N, ContDiffAt ℝ 1 f z) ∧
      (∀ z ∈ N, 0 ≤ z 0 → (z ∈ chartSet x S ↔ f z = 0)) ∧ (∃ e, 0 < fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x) e) ∧
      ∃ u : Euc (n + 1), 0 < u 0 ∧ fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x) u = 0 := by
  obtain ⟨G, hG0, hG, hinj, hpos, hin, hout, hsurj⟩ := exists_extended_sheet hx
  obtain ⟨K, V₁, hV₁, hK⟩ := exists_dist_bound hG hinj
  obtain ⟨e, he⟩ := exists_not_mem_range (fderiv ℝ G 0)
  let V : Set (Euc n) := V₁ ∩ {y | (0 ≤ y 0 → G y ∈ chartSet x S) ∧ (y 0 < 0 → (G y) 0 < 0)}
  have hV : V ∈ 𝓝 (0 : Euc n) := inter_mem hV₁ (hin.and hout)
  have h0V : (0 : Euc n) ∈ V₁ := mem_of_mem_nhds hV₁
  obtain ⟨f, O, hO, h0O, -, hs, hz, hd, -, -⟩ := exists_graph_box (T := G '' V) hG hinj he
    (mem_of_superset hV fun y hy => ⟨y, hy, rfl⟩) (fun V' hV' => by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV'
      have hK1 : (0 : ℝ) < K + 1 := by positivity
      filter_upwards [ball_mem_nhds (G 0) (div_pos hε hK1)] with z hz hzT
      obtain ⟨y, hy, rfl⟩ := hzT
      refine ⟨y, hball ?_, rfl⟩
      have h1 := hK y hy.1 0 h0V
      have h2 : dist (G y) (G 0) * (K + 1) < ε := (lt_div_iff₀ hK1).1 (mem_ball.1 hz)
      have h3 : (K : ℝ) * dist (G y) (G 0) ≤ dist (G y) (G 0) * (K + 1) := by
        have h4 : (0 : ℝ) ≤ dist (G y) (G 0) := dist_nonneg
        linarith
      exact mem_ball.2 (h1.trans_lt (h3.trans_lt h2))) (V₀ := V) hV (N₀ := univ) univ_mem
  have hzero : ∀ w, fderiv ℝ f (G 0) (fderiv ℝ G 0 w) = 0 := by
    intro w
    have h1 : (fun y => f (G y)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hG.continuousAt.eventually (hO.mem_nhds h0O), hV] with y h2 h3
      exact (hz _ h2).1 ⟨y, h3, rfl⟩
    have h2 : fderiv ℝ (fun y => f (G y)) 0 = 0 := by rw [h1.fderiv_eq, fderiv_const_apply]
    have h3 : fderiv ℝ (fun y => f (G y)) 0 = (fderiv ℝ f (G 0)).comp (fderiv ℝ G 0) :=
      fderiv_comp 0 ((hs _ h0O).differentiableAt (by simp)) (hG.differentiableAt (by simp))
    rw [h2] at h3
    exact (congrArg (fun L => L w) h3).symm
  rw [← hG0]
  refine ⟨_, inter_mem (hO.mem_nhds h0O) (hsurj V hV), f, fun z hz' => hs z hz'.1, fun z hz' hz0 => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    ⟨e, hd _ h0O⟩, _, hpos, hzero _⟩
  · obtain ⟨y, hy, -, rfl⟩ := hz'.2 h1
    exact (hz _ hz'.1).1 ⟨y, hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := (hz _ hz'.1).2 h1
    refine hy.2.1 (not_lt.1 fun h2 => ?_)
    exact absurd (hy.2.2 h2) (not_lt.2 hz0)

omit [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
theorem chartSet_nonneg {S : Set M} {x : M} {z : Euc (n + 1)} (hz : z ∈ chartSet x S) : 0 ≤ z 0 := by
  have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x hz.1
  rw [range_modelWithCornersEuclideanHalfSpace] at h1
  exact h1

/-- A hypersurface that meets the boundary of the manifold orthogonally at `x` and one that touches it at `x` from inside meet in more than a set of
`(n - 1)`-dimensional measure zero. -/
theorem not_mem_regInterior_of_regBoundary [NeZero n] (hn : 2 ≤ n) {S S' U : Set M} {x : M} (hx : x ∈ regBoundary n S)
    (hU : U ∈ 𝓝 x) (hnull : μH[(n : ℝ) - 1] (S ∩ S' ∩ U) = 0) : x ∉ regInterior n S' := by
  intro hx'
  have hxs := mem_extChartAt_source (I := 𝓡∂ (n + 1)) x
  have hzx : chartInv x (extChartAt (𝓡∂ (n + 1)) x x) = x := (extChartAt (𝓡∂ (n + 1)) x).left_inv hxs
  have hz0 : (extChartAt (𝓡∂ (n + 1)) x x) 0 = 0 := by
    obtain ⟨F, B, W, -, h0, -, hF0, -, -, -, -, h1⟩ := hx.2.1
    exact (mem_boundary_iff hxs).1 (by rw [← hF0]; exact h1 0 h0 rfl)
  obtain ⟨N, hN, f, hfs, hfz, ⟨e, he⟩, u, hu0, hu⟩ := exists_side_of_regBoundary hx
  obtain ⟨G, hG⟩ := hx'.2.1.exists_param hxs
  obtain ⟨ρ, hρ, hnull'⟩ := exists_null_preimage (by omega) hU hnull hG.zero hG.contDiff hG.injective
  have hNe : ∀ᶠ y in 𝓝 (0 : Euc n), G y ∈ N := hG.contDiff.continuousAt.eventually (by rw [hG.zero]; exact hN)
  have hGc : ∀ᶠ y in 𝓝 (0 : Euc n), ContinuousAt G y :=
    (hG.contDiff.eventually (by simp)).mono fun y hy => hy.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hNe.and (hG.mem.and (hGc.and (ball_mem_nhds (0 : Euc n) hρ))))
  -- `f` has a definite sign along the second hypersurface
  have hsign := sign_of_zeros_subset_null hn (convex_ball (0 : Euc n) δ)
    (by rw [isOpen_ball.interior_eq]; exact ⟨0, mem_ball_self hδ⟩) hnull' (u := fun y => f (G y))
    (fun y hy => (ContinuousAt.comp (g := f) (hfs _ (hball hy).1).continuousAt (hball hy).2.2.1).continuousWithinAt)
    (fun y hy hy0 => ⟨(hball hy).2.2.2, (hball hy).2.1.1,
      ((hfz _ (hball hy).1 (chartSet_nonneg (hball hy).2.1)).2 hy0).2, (hball hy).2.1.2⟩)
  have hf0 : f (G 0) = 0 := by
    rw [hG.zero]
    exact (hfz _ (mem_of_mem_nhds hN) hz0.ge).1 ⟨(extChartAt (𝓡∂ (n + 1)) x).map_source hxs, by rw [hzx]; exact hx.1⟩
  have hd : HasFDerivAt (fun y => f (G y)) ((fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x)).comp (fderiv ℝ G 0)) 0 := by
    rw [← hG.zero]
    exact HasFDerivAt.comp (g := f) 0 ((hfs _ (by rw [hG.zero]; exact mem_of_mem_nhds hN)).differentiableAt (by simp)).hasFDerivAt
      (hG.contDiff.differentiableAt (by simp)).hasFDerivAt
  have hd0 : (fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x)).comp (fderiv ℝ G 0) = 0 := by
    rcases hsign with h1 | h1
    · refine IsLocalMin.hasFDerivAt_eq_zero (f := fun y => f (G y)) ?_ hd
      filter_upwards [ball_mem_nhds (0 : Euc n) hδ] with y hy
      rw [hf0]; exact h1 y hy
    · refine IsLocalMax.hasFDerivAt_eq_zero (f := fun y => f (G y)) ?_ hd
      filter_upwards [ball_mem_nhds (0 : Euc n) hδ] with y hy
      rw [hf0]; exact h1 y hy
  -- the tangent plane of the second hypersurface is the edge of the half space
  let pr : Euc (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  have hrange : LinearMap.range (fderiv ℝ G 0).toLinearMap = LinearMap.ker pr.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, rfl⟩
      have h1 : HasFDerivAt (fun y => (G y) 0) (pr.comp (fderiv ℝ G 0)) 0 :=
        pr.hasFDerivAt.comp 0 (hG.contDiff.differentiableAt (by simp)).hasFDerivAt
      have h2 : IsLocalMin (fun y => (G y) 0) 0 := by
        filter_upwards [hG.mem] with y hy
        simp only [hG.zero, hz0]
        exact chartSet_nonneg hy
      exact congrArg (fun L => L w) (h2.hasFDerivAt_eq_zero h1)
    · have h1 : finrank ℝ (LinearMap.range (fderiv ℝ G 0).toLinearMap) = n := by
        rw [LinearMap.finrank_range_of_inj hG.injective]
        exact finrank_euclideanSpace_fin
      have h2 := LinearMap.finrank_range_add_finrank_ker pr.toLinearMap
      have h3 : LinearMap.range pr.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨EuclideanSpace.single 0 t, by
        change (EuclideanSpace.single (0 : Fin (n + 1)) t : Euc (n + 1)) 0 = t
        simp⟩
      rw [h3, finrank_top, finrank_self, finrank_euclideanSpace_fin] at h2
      omega
  have h1 : e - (e 0 / u 0) • u ∈ LinearMap.range (fderiv ℝ G 0).toLinearMap := by
    rw [hrange]
    change e 0 - e 0 / u 0 * u 0 = 0
    rw [div_mul_cancel₀ _ hu0.ne', sub_self]
  obtain ⟨w, hw⟩ := h1
  have h2 : fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x) (e - (e 0 / u 0) • u) = 0 := by
    rw [← hw]
    exact congrArg (fun L => L w) hd0
  rw [map_sub, map_smul, hu, smul_zero, sub_zero] at h2
  exact he.ne' h2

/-- The same as `liesOnOneSide_of_regInterior` at a point of both regular boundaries. -/
theorem liesOnOneSide_of_regBoundary [NeZero n] (hn : 2 ≤ n) {S S' U : Set M} {x : M} (hx : x ∈ regBoundary n S)
    (hx' : x ∈ regBoundary n S') (hU : U ∈ 𝓝 x) (hnull : μH[(n : ℝ) - 1] (S ∩ S' ∩ U) = 0) :
    LiesOnOneSide (n := n) S S' x := by
  obtain ⟨N, hN, f, hfs, hfz, ⟨e, he⟩, -⟩ := exists_side_of_regBoundary hx
  obtain ⟨G, hG0, hG, hinj, -, hin, -, hsurj⟩ := exists_extended_sheet hx'
  obtain ⟨ρ, hρ, hnull'⟩ := exists_null_preimage (by omega) hU hnull hG0 hG hinj
  have hNe : ∀ᶠ y in 𝓝 (0 : Euc n), G y ∈ N := hG.continuousAt.eventually (by rw [hG0]; exact hN)
  have hGc : ∀ᶠ y in 𝓝 (0 : Euc n), ContinuousAt G y := (hG.eventually (by simp)).mono fun y hy => hy.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hNe.and (hin.and (hGc.and (ball_mem_nhds (0 : Euc n) hρ))))
  have hc0 : Continuous fun y : Euc n => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous
  have hconv : Convex ℝ (ball (0 : Euc n) δ ∩ {y | 0 ≤ y 0}) :=
    (convex_ball _ _).inter ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap)
  have hint : (interior (ball (0 : Euc n) δ ∩ {y | 0 ≤ y 0})).Nonempty := by
    have h1 : ‖(EuclideanSpace.single 0 1 : Euc n)‖ = 1 := by simp
    refine ⟨(δ / 2) • EuclideanSpace.single 0 1, mem_interior_iff_mem_nhds.2 (inter_mem (isOpen_ball.mem_nhds ?_)
      (mem_of_superset ((isOpen_lt continuous_const hc0).mem_nhds ?_) fun z (hz : 0 < z 0) => hz.le))⟩
    · rw [mem_ball_zero_iff, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change 0 < δ / 2 * (EuclideanSpace.single 0 1 : Euc n) 0
      simp [hδ]
  have hsign := sign_of_zeros_subset_null hn hconv hint hnull' (u := fun y => f (G y))
    (fun y hy => (ContinuousAt.comp (g := f) (hfs _ (hball hy.1).1).continuousAt (hball hy.1).2.2.1).continuousWithinAt)
    (fun y hy hy0 => by
      have h1 := (hball hy.1).2.1 hy.2
      exact ⟨(hball hy.1).2.2.2, h1.1, ((hfz _ (hball hy.1).1 (chartSet_nonneg h1)).2 hy0).2, h1.2⟩)
  have hN' := hsurj (ball 0 δ) (ball_mem_nhds _ hδ)
  rw [hG0] at hN'
  rcases hsign with h1 | h1
  · refine ⟨_, inter_mem hN hN', f, fun z hz => hfs z hz.1, fun h2 => ?_, fun z hz => hfz z hz.1, fun z hz hzS => ?_⟩
    · rw [h2] at he
      exact lt_irrefl _ he
    · obtain ⟨y, hy, hy0, rfl⟩ := hz.2 hzS
      exact h1 y ⟨hy, hy0⟩
  · refine ⟨_, inter_mem hN hN', fun z => -f z, fun z hz => (hfs z hz.1).neg, fun h2 => ?_, fun z hz hz0 => ?_, fun z hz hzS => ?_⟩
    · rw [fderiv_fun_neg, neg_eq_zero] at h2
      rw [h2] at he
      exact lt_irrefl _ he
    · rw [neg_eq_zero]
      exact hfz z hz.1 hz0
    · obtain ⟨y, hy, hy0, rfl⟩ := hz.2 hzS
      exact neg_nonneg.2 (h1 y ⟨hy, hy0⟩)

/-- **Common regular points** (proof of Lemma 2.3).  Let `n ≥ 2`, and let two hypersurfaces meet near a common regular point `x` only in a set of
`(n - 1)`-dimensional measure zero.  Then `x` is a regular boundary point of both or of none, and the second hypersurface lies
near `x` on one side of the first. -/
theorem liesOnOneSide_of_reg [NeZero n] (hn : 2 ≤ n) {S S' U : Set M} {x : M} (hx : x ∈ reg n S) (hx' : x ∈ reg n S')
    (hU : U ∈ 𝓝 x) (hnull : μH[(n : ℝ) - 1] (S ∩ S' ∩ U) = 0) :
    (x ∈ regBoundary n S ↔ x ∈ regBoundary n S') ∧ LiesOnOneSide (n := n) S S' x := by
  have hnull' : μH[(n : ℝ) - 1] (S' ∩ S ∩ U) = 0 := by rwa [inter_comm S' S]
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · refine ⟨⟨fun h => ?_, fun h => ?_⟩, liesOnOneSide_of_regInterior hn hx hx' hU hnull⟩
    · exact absurd hx' (not_mem_regInterior_of_regBoundary hn h hU hnull)
    · exact absurd hx (not_mem_regInterior_of_regBoundary hn h hU hnull')
  · exact absurd hx (not_mem_regInterior_of_regBoundary hn hx' hU hnull')
  · exact absurd hx' (not_mem_regInterior_of_regBoundary hn hx hU hnull)
  · exact ⟨⟨fun _ => hx', fun _ => hx⟩, liesOnOneSide_of_regBoundary hn hx hx' hU hnull⟩

end FreeBoundaryYau
