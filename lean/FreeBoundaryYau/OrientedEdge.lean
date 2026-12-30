-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.OrientedInterior
public import FreeBoundaryYau.BoundarySheet

/-!
# The unit normal to the positive side near a point of the regular boundary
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

/-- Two continuous fields on `S` near `q` that agree up to the sign near `q` and agree at `q`, agree on `S` near `q`. -/
theorem eventually_eq_of_eq_or_neg {S : Set M} {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    {ν μ : Field n M} (hν : ContinuousAt (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q)
    (hμ : ContinuousAt (fun y => (⟨y, μ y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q)
    (h : ∀ᶠ y in 𝓝[S] q, μ y = ν y ∨ μ y = -ν y) (h0 : ν q ≠ 0) (heq : μ q = ν q) :
    ∀ᶠ y in 𝓝[S] q, μ y = ν y := by
  have h1 : ContinuousAt (fun y => chartVec x y (ν y) + chartVec x y (μ y)) q :=
    (continuousAt_chartVec (ν := ν) hq hν).add (continuousAt_chartVec (ν := μ) hq hμ)
  have h2 : chartVec x q (ν q) + chartVec x q (μ q) ≠ 0 := by
    intro h2
    rw [heq, ← chartVec_add] at h2
    have h3 : ν q + ν q = 0 := (chartVec_bijective hq).1 (h2.trans (by
      have h4 := chartVec_smul x q 0 (0 : TangentSpace (𝓡∂ (n + 1)) q)
      rw [zero_smul, zero_smul] at h4
      exact h4.symm))
    rw [← two_smul ℝ] at h3
    exact h0 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (h1.eventually_ne h2)] with y h3 h4
  rcases h3 with h3 | h3
  · exact h3
  · refine absurd ?_ h4
    rw [h3, chartVec_neg, add_neg_cancel]

/-- A sheet with boundary near a point of the regular boundary, with small parameters. -/
theorem exists_edge_param [NeZero n] {S : Set M} {q₀ : M} (hq₀ : q₀ ∈ regBoundary n S) :
    ∃ (F : EuclideanHalfSpace n → M) (ρ : ℝ), 0 < ρ ∧ F 0 = q₀ ∧
      (∀ y : EuclideanHalfSpace n, ‖y.1‖ < ρ → ContinuousAt F y ∧ F y ∈ S ∧ (0 < y.1 0 → F y ∉ (𝓡∂ (n + 1)).boundary M)) ∧
      (∀ y : EuclideanHalfSpace n, ‖y.1‖ < ρ → y.1 0 = 0 → F y ∈ (𝓡∂ (n + 1)).boundary M) ∧
      ∀ r > 0, ∃ V ∈ 𝓝 q₀, S ∩ V ⊆ F '' {y | ‖y.1‖ < r} := by
  obtain ⟨hS, ⟨F, B, W, hB, h0B, hW, hF0, hF, hF', hFe, hFS, hbd⟩, W', ν, hW', hqW', -, -, hort⟩ := id hq₀
  obtain ⟨v, hv, hv'⟩ := hort q₀ ⟨hS, hqW'⟩ hq₀.2.1
  subst hF0
  obtain ⟨ρ, hρ, hr⟩ := exists_radius_boundarySheet hB h0B hW hF hF' hFe hFS hbd ⟨v, hv, hv'.2.1⟩
  have hmem : ∀ y ∈ B, F y ∈ S ∩ W := fun y hy => by rw [← hFS]; exact ⟨y, hy, rfl⟩
  refine ⟨F, ρ, hρ, rfl, fun y hy => ⟨(hF.contMDiffAt (hB.mem_nhds (hr y hy).1)).continuousAt,
    (hmem y (hr y hy).1).1, (hr y hy).2⟩, fun y hy => hbd y (hr y hy).1, fun r hr0 => ?_⟩
  have hball : {y : EuclideanHalfSpace n | ‖y.1‖ < r} ∈ 𝓝 (0 : EuclideanHalfSpace n) := by
    have h1 : Continuous fun y : EuclideanHalfSpace n => ‖y.1‖ := continuous_subtype_val.norm
    refine (isOpen_lt h1 continuous_const).mem_nhds ?_
    change ‖(0 : Euc n)‖ < r
    rwa [norm_zero]
  have hVB : (Subtype.val : B → EuclideanHalfSpace n) ⁻¹' {y | ‖y.1‖ < r} ∈ 𝓝 (⟨0, h0B⟩ : B) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hball
  rw [hFe.isInducing.nhds_eq_comap] at hVB
  obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hVB
  change U ∈ 𝓝 (F 0) at hU
  refine ⟨W ∩ U, inter_mem (hW.mem_nhds (hmem 0 h0B).2) hU, fun q hq => ?_⟩
  have h4 : q ∈ F '' B := by rw [hFS]; exact ⟨hq.1, hq.2.1⟩
  obtain ⟨y, hy, rfl⟩ := h4
  exact ⟨y, @hUV ⟨y, hy⟩ hq.2.2, rfl⟩

/-- The points of the edge are limits of points of `S` in the interior of the manifold. -/
theorem edge_mem_closure [NeZero n] {S : Set M} {F : EuclideanHalfSpace n → M} {ρ : ℝ}
    (hF : ∀ y : EuclideanHalfSpace n, ‖y.1‖ < ρ →
      ContinuousAt F y ∧ F y ∈ S ∧ (0 < y.1 0 → F y ∉ (𝓡∂ (n + 1)).boundary M))
    {y : EuclideanHalfSpace n} (hy : ‖y.1‖ < ρ) : F y ∈ closure (S \ (𝓡∂ (n + 1)).boundary M) := by
  have hval : ∀ t : ℝ, (y.1 + max t 0 • (EuclideanSpace.single 0 1 : Euc n)) 0 = y.1 0 + max t 0 := fun t => by
    change y.1 0 + max t 0 * (EuclideanSpace.single 0 1 : Euc n) 0 = _
    simp
  let g : ℝ → EuclideanHalfSpace n := fun t =>
    ⟨y.1 + max t 0 • (EuclideanSpace.single 0 1 : Euc n), by
      rw [hval]; exact add_nonneg y.2 (le_max_right _ _)⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hg0 : g 0 = y := Subtype.ext (by simp [g])
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 y) := by
    have h1 := hg.tendsto 0
    rw [hg0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(g t).1‖ < ρ := by
    have h1 : Continuous fun y : EuclideanHalfSpace n => ‖y.1‖ := continuous_subtype_val.norm
    exact hlim.eventually ((isOpen_lt h1 continuous_const).mem_nhds hy)
  refine mem_closure_of_tendsto ((hF y hy).1.tendsto.comp hlim) ?_
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  refine ⟨(hF _ ht).2.1, (hF _ ht).2.2 ?_⟩
  change 0 < (y.1 + max t 0 • (EuclideanSpace.single 0 1 : Euc n)) 0
  rw [hval, max_eq_left ht0.le]
  exact add_pos_of_nonneg_of_pos y.2 ht0

/-- A point of the regular boundary is a limit of points of `S` in the interior of the manifold. -/
theorem regBoundary_subset_closure [NeZero n] (S : Set M) :
    regBoundary n S ⊆ closure (S \ (𝓡∂ (n + 1)).boundary M) := by
  intro q hq
  obtain ⟨F, ρ, hρ, hF0, hF, -, -⟩ := exists_edge_param hq
  rw [← hF0]
  refine edge_mem_closure hF ?_
  change ‖(0 : Euc n)‖ < ρ
  rwa [norm_zero]

private theorem sign_near [NeZero n] {S : Set M} {x : M} {r : ℝ} {s : Euc (n + 1) → ℤˣ}
    (h : IsChartSign S (sing n S) x r s) {ν₀ : Field n M} {W₀ : Set M} (hW₀ : IsOpen W₀)
    (hν₀ : IsUnitNormalOn ν₀ S (S ∩ W₀) W₀) {q : M} (hqS : q ∈ S) (hqr : q ∈ regInterior n S) (hqW : q ∈ W₀)
    (hqb : q ∉ (𝓡∂ (n + 1)).boundary M) (hsrc : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (hball : extChartAt (𝓡∂ (n + 1)) x q ∈ ball (extChartAt (𝓡∂ (n + 1)) x x) r) :
    (∀ᶠ y in 𝓝[S] q, IsPositiveSide x s y (ν₀ y)) ∨ ∀ᶠ y in 𝓝[S] q, IsPositiveSide x s y (-ν₀ y) := by
  obtain ⟨V₁, ν₁, hqV₁, hν₁⟩ := h.exists_oriented hqr hsrc hball
  have hint : IsOpen ((𝓡∂ (n + 1)).boundary M)ᶜ :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  have hbd : ∀ y ∈ regBoundary n S, y ∈ (𝓡∂ (n + 1)).boundary M := fun y hy => by
    obtain ⟨F, B, W, -, h0, -, hF0, -, -, -, -, h1⟩ := hy.2.1
    rw [← hF0]
    exact h1 0 h0 rfl
  -- near `q` the two fields agree up to the sign
  have hpm : ∀ᶠ y in 𝓝[S] q, y ∈ S ∩ V₁ ∧ y ∉ (𝓡∂ (n + 1)).boundary M ∧ (ν₁ y = ν₀ y ∨ ν₁ y = -ν₀ y) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hν₁.isOpen.mem_nhds hqV₁),
      mem_nhdsWithin_of_mem_nhds (hW₀.mem_nhds hqW), mem_nhdsWithin_of_mem_nhds (hint.mem_nhds hqb)] with y h1 h2 h3 h4
    have h5 : y ∈ regInterior n S := (hν₁.reg ⟨h1, h2⟩).resolve_right fun h6 => h4 (hbd y h6)
    haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) y) :=
      inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
    have h6 : finrank ℝ (TangentSpace (𝓡∂ (n + 1)) y) = n + 1 := finrank_tangentSpace y
    have h7 : finrank ℝ (tangentPlane n S y) = n := finrank_tangentPlane h5
    exact ⟨⟨h1, h2⟩, h4, eq_or_eq_neg_of_normal (V := TangentSpace (𝓡∂ (n + 1)) y) (P := tangentPlane n S y) h6 h7
      (ν := ν₀ y) (μ := ν₁ y) (hν₀.norm_eq y ⟨h1, h3⟩) (hν₁.norm_eq y ⟨h1, h2⟩) (hν₀.normal y ⟨h1, h3⟩)
      (hν₁.normal y ⟨h1, h2⟩)⟩
  have hc₀ : ContinuousAt (fun y => (⟨y, ν₀ y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q :=
    (hν₀.smooth.contMDiffAt (hW₀.mem_nhds hqW)).continuousAt
  have hc₀' : ContinuousAt (fun y => (⟨y, -ν₀ y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q :=
    (hν₀.neg.smooth.contMDiffAt (hW₀.mem_nhds hqW)).continuousAt
  have hc₁ := hν₁.cont q ⟨hqS, hqV₁⟩
  have hne : ν₀ q ≠ 0 := fun h1 => by
    have h2 := hν₀.norm_eq q ⟨hqS, hqW⟩
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  rcases (hpm.self_of_nhdsWithin hqS).2.2 with he | he
  · left
    have h1 := eventually_eq_of_eq_or_neg hsrc hc₀ hc₁ (hpm.mono fun y hy => hy.2.2) hne he
    filter_upwards [h1, hpm] with y h2 h3
    rw [← h2]
    exact hν₁.side y h3.1 (Or.inl h3.2.1)
  · right
    have h1 := eventually_eq_of_eq_or_neg (ν := fun y => -ν₀ y) hsrc hc₀' hc₁
      (hpm.mono fun y hy => hy.2.2.symm.imp id fun h2 => by rw [h2, neg_neg]) (neg_ne_zero.2 hne) he
    filter_upwards [h1, hpm] with y h2 h3
    have h4 := hν₁.side y h3.1 (Or.inl h3.2.1)
    rwa [h2] at h4

/-- Near a point of the regular boundary there is a continuous unit normal that points to the side `s = 1`. -/
theorem IsChartSign.exists_oriented_edge [NeZero n] {S : Set M} {x : M} {r : ℝ} {s : Euc (n + 1) → ℤˣ}
    (h : IsChartSign S (sing n S) x r s) {q₀ : M} (hq₀ : q₀ ∈ regBoundary n S)
    (hsrc : q₀ ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (hball : extChartAt (𝓡∂ (n + 1)) x q₀ ∈ ball (extChartAt (𝓡∂ (n + 1)) x x) r) :
    ∃ (V : Set M) (ν : Field n M), q₀ ∈ V ∧ IsOriented S x s V ν := by
  classical
  obtain ⟨F, ρ, hρ, hF0, hF, hedge, hsurj⟩ := exists_edge_param hq₀
  have hind : IsInducing (fun y : EuclideanHalfSpace n => y.1) := ⟨rfl⟩
  obtain ⟨hq₀S, -, W₀, ν₀, hW₀, hqW₀, hν₀, -, -⟩ := id hq₀
  obtain ⟨U, hU, hqU, hUreg⟩ := exists_isOpen_inter_subset_reg n (S := S) (Or.inr hq₀)
  have hbd : ∀ y ∈ regBoundary n S, y ∈ (𝓡∂ (n + 1)).boundary M := fun y hy => by
    obtain ⟨F, B, W, -, h0, -, hF0, -, -, -, -, h1⟩ := hy.2.1
    rw [← hF0]
    exact h1 0 h0 rfl
  -- a neighborhood of `q₀` with all properties
  let D : Set M := U ∩ W₀ ∩ ((extChartAt (𝓡∂ (n + 1)) x).source ∩
    extChartAt (𝓡∂ (n + 1)) x ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) x x) r)
  have hD : IsOpen D := (hU.inter hW₀).inter
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball)
  have hqD : q₀ ∈ D := ⟨⟨hqU, hqW₀⟩, hsrc, hball⟩
  have h0ρ : ‖(0 : EuclideanHalfSpace n).1‖ < ρ := by
    change ‖(0 : Euc n)‖ < ρ
    rwa [norm_zero]
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ y : EuclideanHalfSpace n, ‖y.1‖ < δ → F y ∈ D := by
    have h1 : F ⁻¹' D ∈ 𝓝 (0 : EuclideanHalfSpace n) :=
      (hF 0 h0ρ).1.preimage_mem_nhds (by rw [hF0]; exact hD.mem_nhds hqD)
    rw [hind.nhds_eq_comap, mem_comap] at h1
    obtain ⟨O, hO, hOs⟩ := h1
    obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨δ, hδ, fun y hy => hOs (hδO ?_)⟩
    change y.1 ∈ ball (0 : Euc n) δ
    exact mem_ball_zero_iff.2 hy
  let r₁ := min ρ δ
  have hr₁ : 0 < r₁ := lt_min hρ hδ
  let H : Set (EuclideanHalfSpace n) := {y | ‖y.1‖ < r₁ ∧ 0 < y.1 0}
  have hH : ∀ y ∈ H, F y ∈ S ∧ F y ∉ (𝓡∂ (n + 1)).boundary M ∧ F y ∈ D ∧ F y ∈ regInterior n S ∧ ContinuousAt F y := by
    rintro y ⟨hy, hy0⟩
    obtain ⟨h1, h2, h3⟩ := hF y (hy.trans_le (min_le_left _ _))
    have h4 := hδD y (hy.trans_le (min_le_right _ _))
    exact ⟨h2, h3 hy0, h4, (hUreg ⟨h2, h4.1.1⟩).resolve_right fun h5 => h3 hy0 (hbd _ h5), h1⟩
  have hHo : IsOpen H := by
    have h1 : Continuous fun y : EuclideanHalfSpace n => ‖y.1‖ := continuous_subtype_val.norm
    have h2 : Continuous fun y : EuclideanHalfSpace n => y.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.comp continuous_subtype_val
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)
  have hHc : IsPreconnected H := by
    rw [← hind.isPreconnected_image]
    have h1 : (fun y : EuclideanHalfSpace n => y.1) '' H = ball (0 : Euc n) r₁ ∩ {z | 0 < z 0} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨mem_ball_zero_iff.2 hy.1, hy.2⟩
      · rintro ⟨hz, hz0⟩
        exact ⟨⟨z, le_of_lt hz0⟩, ⟨mem_ball_zero_iff.1 hz, hz0⟩, rfl⟩
    rw [h1]
    refine ((convex_ball _ _).inter ?_).isPreconnected
    exact (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap
  -- the sign of `ν₀` along the sheet
  have hnear : ∀ y ∈ H, (∀ᶠ w in 𝓝 y, IsPositiveSide x s (F w) (ν₀ (F w))) ∨
      ∀ᶠ w in 𝓝 y, IsPositiveSide x s (F w) (-ν₀ (F w)) := by
    intro y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH y hy
    have h6 : Tendsto F (𝓝 y) (𝓝[S] (F y)) :=
      tendsto_nhdsWithin_iff.2 ⟨h5, by filter_upwards [hHo.mem_nhds hy] with w hw using (hH w hw).1⟩
    exact (sign_near h hW₀ hν₀ h1 h4 h3.1.2 h2 h3.2.1 h3.2.2).imp h6.eventually h6.eventually
  have hexcl : ∀ y ∈ H, IsPositiveSide x s (F y) (ν₀ (F y)) → IsPositiveSide x s (F y) (-ν₀ (F y)) → False := by
    intro y hy h1 h2
    obtain ⟨-, h3, h4, -, -⟩ := hH y hy
    refine h1.not_neg h2 (Or.inl (Or.inl ?_))
    have h5 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x ((extChartAt (𝓡∂ (n + 1)) x).map_source h4.2.1)
    rw [range_modelWithCornersEuclideanHalfSpace] at h5
    exact lt_of_le_of_ne h5 fun h6 => h3 ((mem_boundary_iff h4.2.1).2 h6.symm)
  let κ : EuclideanHalfSpace n → ℤˣ := fun y => if IsPositiveSide x s (F y) (ν₀ (F y)) then 1 else -1
  have hκ : ContinuousOn κ H := by
    intro y hy
    have h1 : ∃ c : ℤˣ, ∀ᶠ w in 𝓝 y, κ w = c := by
      rcases hnear y hy with h1 | h1
      · exact ⟨1, h1.mono fun w hw => if_pos hw⟩
      · refine ⟨-1, ?_⟩
        filter_upwards [h1, hHo.mem_nhds hy] with w hw hwH
        exact if_neg fun h2 => hexcl w hwH h2 hw
    obtain ⟨c, hc⟩ := h1
    have h2 : κ y = c := hc.self_of_nhds
    have h3 : ContinuousAt (fun _ : EuclideanHalfSpace n => c) y := continuousAt_const
    exact (h3.congr (hc.mono fun w hw => hw.symm)).continuousWithinAt
  -- one sign for the whole sheet
  obtain ⟨ν, hν, hside⟩ : ∃ ν : Field n M, IsUnitNormalOn ν S (S ∩ W₀) W₀ ∧
      ∀ y ∈ H, IsPositiveSide x s (F y) (ν (F y)) := by
    by_cases hall : ∀ y ∈ H, IsPositiveSide x s (F y) (ν₀ (F y))
    · exact ⟨ν₀, hν₀, hall⟩
    · push Not at hall
      obtain ⟨y₂, hy₂, h2⟩ := hall
      refine ⟨_, hν₀.neg, fun y hy => ?_⟩
      have h3 : κ y = κ y₂ := hHc.constant hκ hy hy₂
      have h4 : ¬ IsPositiveSide x s (F y) (ν₀ (F y)) := fun h5 => by
        have h6 : κ y = 1 := if_pos h5
        have h7 : κ y₂ = -1 := if_neg h2
        rw [h6, h7] at h3
        exact absurd h3 (by decide)
      exact ((hnear y hy).resolve_left fun h5 => h4 h5.self_of_nhds).self_of_nhds
  obtain ⟨V₀, hV₀, hV₀S⟩ := hsurj r₁ hr₁
  obtain ⟨V₂, hV₂s, hV₂, hqV₂⟩ := mem_nhds_iff.1 hV₀
  refine ⟨V₂ ∩ D, ν, ⟨hqV₂, hqD⟩, hV₂.inter hD, fun q hq => hq.2.2.1, fun q hq => hUreg ⟨hq.1, hq.2.2.1.1⟩,
    fun q hq => (hν.smooth.contMDiffAt (hW₀.mem_nhds hq.2.2.1.2)).continuousAt,
    fun q hq => hν.norm_eq q ⟨hq.1, hq.2.2.1.2⟩, fun q hq => hν.normal q ⟨hq.1, hq.2.2.1.2⟩, fun q hq hqside => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hV₀S ⟨hq.1, hV₂s hq.2.1⟩
  rcases (show 0 ≤ y.1 0 from y.2).lt_or_eq with hy0 | hy0
  · exact hside y ⟨hy, hy0⟩
  · -- a point of the edge
    exfalso
    have hyρ : ‖y.1‖ < ρ := lt_of_lt_of_le hy (min_le_left _ _)
    have h1 := edge_mem_closure hF hyρ
    exact hqside.elim (fun h2 => h2 (hedge y hyρ hy0.symm)) fun h2 => h2 h1

end FreeBoundaryYau
