-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.CrossingRatio
public import FreeBoundaryYau.ExtendedSheet
public import FreeBoundaryYau.OrientedEdge

/-!
# The two sides of a hypersurface at its free boundary

Near a point of the regular boundary the hypersurface divides small neighborhoods in the manifold into two connected sides, and a sign
that changes exactly across the hypersurface takes one value on each of them.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

/-- The map `(p, t) ↦ G p + t e` for an immersion `G` and a transverse vector `e` is a local homeomorphism at `0`. -/
theorem exists_sheet_homeo {n : ℕ} {G : Euc n → Euc (n + 1)} (hG : ContDiffAt ℝ 1 G 0)
    (hinj : Function.Injective (fderiv ℝ G 0)) {e : Euc (n + 1)} (he : ∀ p, fderiv ℝ G 0 p ≠ e) :
    ∃ θ : OpenPartialHomeomorph (Euc n × ℝ) (Euc (n + 1)), ((0 : Euc n), (0 : ℝ)) ∈ θ.source ∧ ∀ a, θ a = G a.1 + a.2 • e := by
  set G' := fderiv ℝ G 0 with hG'
  let Ψ : Euc n × ℝ → Euc (n + 1) := fun q => G q.1 + q.2 • e
  let L : Euc n × ℝ →L[ℝ] Euc (n + 1) :=
    G'.comp (ContinuousLinearMap.fst ℝ (Euc n) ℝ) + (ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight e
  have hLv : ∀ q, L q = G' q.1 + q.2 • e := fun q => rfl
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, t⟩ hq
    rw [hLv] at hq
    have ht : t = 0 := by
      by_contra ht
      refine he (-(t⁻¹ • p)) ?_
      have h1 : G' p = -(t • e) := eq_neg_of_add_eq_zero_left hq
      rw [map_neg, map_smul, h1, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ ht, one_smul]
    subst ht
    have h1 : G' p = 0 := by simpa using hq
    have h2 : p = 0 := hinj (by rw [h1, map_zero])
    rw [h2]
    rfl
  have hfin : Module.finrank ℝ (Euc n × ℝ) = Module.finrank ℝ (Euc (n + 1)) := by
    simp [Module.finrank_prod]
  let Le : (Euc n × ℝ) ≃L[ℝ] Euc (n + 1) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L : Euc n × ℝ →ₗ[ℝ] Euc (n + 1)) hLinj hfin).toContinuousLinearEquiv
  have hLe : (Le : Euc n × ℝ →L[ℝ] Euc (n + 1)) = L := ContinuousLinearMap.ext fun q => rfl
  have hG0 : HasFDerivAt G G' 0 := (hG.differentiableAt (by simp)).hasFDerivAt
  have hΨs : ContDiffAt ℝ 1 Ψ (0, 0) :=
    (ContDiffAt.comp (g := G) (0, 0) hG contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hΨd : HasFDerivAt Ψ (Le : Euc n × ℝ →L[ℝ] Euc (n + 1)) (0, 0) := by
    rw [hLe]
    have h1 : HasFDerivAt (fun q : Euc n × ℝ => G q.1) (G'.comp (ContinuousLinearMap.fst ℝ (Euc n) ℝ)) (0, 0) :=
      HasFDerivAt.comp (g := G) (0, 0) hG0 hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : Euc n × ℝ => q.2 • e) ((ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight e) (0, 0) :=
      ((ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight e).hasFDerivAt
    exact h1.add h2
  exact ⟨hΨs.toOpenPartialHomeomorph Ψ hΨd (by simp), hΨs.mem_toOpenPartialHomeomorph_source hΨd (by simp), fun a => rfl⟩

/-- A transverse vector that is tangent to the edge of the half space. -/
theorem exists_edge_transverse {n : ℕ} {L : Euc n →L[ℝ] Euc (n + 1)} (hinj : Function.Injective L) {w : Euc n}
    (hw : 0 < (L w) 0) : ∃ e : Euc (n + 1), e 0 = 0 ∧ ∀ p, L p ≠ e := by
  by_contra h
  push Not at h
  let pr : Euc (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  have hle : LinearMap.ker pr.toLinearMap ≤ LinearMap.range L.toLinearMap := fun e he => by
    obtain ⟨p, hp⟩ := h e he
    exact ⟨p, hp⟩
  have h1 : finrank ℝ (LinearMap.range L.toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hinj]
    exact finrank_euclideanSpace_fin
  have h2 := LinearMap.finrank_range_add_finrank_ker pr.toLinearMap
  have h3 : LinearMap.range pr.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨EuclideanSpace.single 0 t, by
    change (EuclideanSpace.single (0 : Fin (n + 1)) t : Euc (n + 1)) 0 = t
    simp⟩
  rw [h3, finrank_top, finrank_self, finrank_euclideanSpace_fin] at h2
  have h4 := Submodule.eq_of_le_of_finrank_eq hle (by rw [h1]; omega)
  have h5 : L w ∈ LinearMap.ker pr.toLinearMap := by rw [h4]; exact ⟨w, rfl⟩
  exact hw.ne' h5

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **The two sides at the free boundary.**  Near a point of the regular boundary there are arbitrarily small neighborhoods that the hypersurface
divides into two connected sides, whose parts in the interior of the manifold are connected, too. -/
theorem exists_box_of_regBoundary [NeZero n] {S : Set M} {q : M} (hq : q ∈ regBoundary n S) {N : Set M} (hN : N ∈ 𝓝 q) :
    ∃ Q P R, IsBox S Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧ IsPreconnected (P \ (𝓡∂ (n + 1)).boundary M) ∧
      IsPreconnected (R \ (𝓡∂ (n + 1)).boundary M) ∧ q ∈ Q ∧ Q ⊆ N := by
  obtain ⟨G, hG0, hG, hinj, hpos, hin, hout, hsurj⟩ := exists_extended_sheet hq
  obtain ⟨e, he0, he⟩ := exists_edge_transverse hinj hpos
  obtain ⟨θ, h0θ, hθ⟩ := exists_sheet_homeo hG hinj he
  set φ := extChartAt (𝓡∂ (n + 1)) q with hφ
  have hqs : q ∈ φ.source := mem_extChartAt_source q
  have hθ0 : θ (0, 0) = φ q := by rw [hθ]; simp [hG0]
  have hcoord : ∀ a, (θ a) 0 = (G a.1) 0 := fun a => by
    rw [hθ]; change (G a.1) 0 + a.2 * e 0 = _; rw [he0]; ring
  -- the coordinate transverse to the boundary along the sheet
  have hGs : ∀ᶠ p in 𝓝 (0 : Euc n), ContDiffAt ℝ 1 G p := hG.eventually (by simp)
  have he1 : (EuclideanSpace.single 0 1 : Euc n) 0 = 1 := by simp
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 (hGs.and (hin.and hout))
  have hzero' : ∀ p ∈ ball (0 : Euc n) ρ₀, p 0 = 0 → (G p) 0 = 0 := by
    intro p hp hp0
    refine le_antisymm ?_ ?_
    · -- a limit of points outside the half space
      have h1 := tendsto_add_smul_nhdsGT p (-EuclideanSpace.single 0 1 : Euc n)
      have hc : Continuous fun z : Euc (n + 1) => z 0 := by fun_prop
      refine le_of_tendsto (hc.continuousAt.tendsto.comp ((hball hp).1.continuousAt.tendsto.comp h1)) ?_
      filter_upwards [h1.eventually (isOpen_ball.mem_nhds hp), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      refine ((hball ht).2.2 ?_).le
      change p 0 + t * -((EuclideanSpace.single 0 1 : Euc n) 0) < 0
      rw [hp0, he1]
      linarith
    · have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) q ((hball hp).2.1 hp0.ge).1
      rw [range_modelWithCornersEuclideanHalfSpace] at h1
      exact h1
  have hzero : ∀ᶠ p in 𝓝 (0 : Euc n), p 0 = 0 → (G p) 0 = 0 := by
    filter_upwards [ball_mem_nhds (0 : Euc n) hρ₀] with p hp using hzero' p hp
  have hplus : ∀ᶠ p in 𝓝 (0 : Euc n), 0 < p 0 → 0 < (G p) 0 := by
    let pr : Euc (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
    have h1 : HasFDerivAt (fun p => (G p) 0) (pr.comp (fderiv ℝ G 0)) 0 :=
      pr.hasFDerivAt.comp 0 (hG.differentiableAt (by simp)).hasFDerivAt
    have hud : UniqueDiffWithinAt ℝ (ball (0 : Euc n) ρ₀ ∩ {y | 0 ≤ y 0}) 0 := by
      have h2 := (𝓡∂ n).uniqueDiffOn 0 (by rw [range_modelWithCornersEuclideanHalfSpace]; simp)
      rw [range_modelWithCornersEuclideanHalfSpace] at h2
      rw [inter_comm]
      exact h2.inter (isOpen_ball.mem_nhds (mem_ball_self hρ₀))
    obtain ⟨r, hr, -, h2⟩ := exists_radius_pos (g := fun p => (G p) 0) hρ₀
      (fun p hp => (pr.contDiff.contDiffAt.comp p (hball hp.1).1).contDiffWithinAt) hzero' (by
        rw [h1.hasFDerivWithinAt.fderivWithin hud]
        exact hpos)
    filter_upwards [ball_mem_nhds (0 : Euc n) hr] with p hp using h2 p (mem_ball_zero_iff.1 hp)
  -- a radius for which everything holds
  obtain ⟨ρ, hρ, hρs, hρ1⟩ : ∃ ρ > 0, ball ((0 : Euc n), (0 : ℝ)) ρ ⊆ θ.source ∧ ∀ p ∈ ball (0 : Euc n) ρ,
      (0 ≤ p 0 → G p ∈ chartSet q S) ∧ (p 0 < 0 → (G p) 0 < 0) ∧ (p 0 = 0 → (G p) 0 = 0) ∧ (0 < p 0 → 0 < (G p) 0) := by
    obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.mem_nhds_iff.1 (θ.open_source.mem_nhds h0θ)
    obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.mem_nhds_iff.1 (hin.and (hout.and (hzero.and hplus)))
    exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (ball_subset_ball (min_le_left _ _)).trans h1, fun p hp =>
      h2 (ball_subset_ball (min_le_right _ _) hp)⟩
  have hnear : ∀ᶠ z in 𝓝 (φ q), (0 ≤ z 0 → z ∈ φ.target ∧ chartInv q z ∈ N) ∧
      (z ∈ chartSet q S → ∃ p ∈ ball (0 : Euc n) ρ, 0 ≤ p 0 ∧ G p = z) := by
    refine Filter.Eventually.and ?_ (by rw [← hG0]; exact hsurj _ (ball_mem_nhds _ hρ))
    have h1 : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] (φ q), z ∈ φ.target ∧ chartInv q z ∈ N := by
      have h3 : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] (φ q), z ∈ φ.target := extChartAt_target_mem_nhdsWithin q
      refine h3.and ?_
      have h2 : ContinuousWithinAt (chartInv q) φ.target (φ q) := continuousOn_extChartAt_symm q _ (φ.map_source hqs)
      have h4 : ContinuousWithinAt (chartInv q) (range (𝓡∂ (n + 1))) (φ q) :=
        h2.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin q)
      refine h4.eventually ?_
      have h5 : chartInv q (φ q) = q := φ.left_inv hqs
      rw [h5]
      exact hN
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact eventually_nhdsWithin_iff.1 h1
  obtain ⟨r, hr, hrρ, hrn⟩ : ∃ r > 0, r ≤ ρ ∧ ∀ a ∈ ball ((0 : Euc n), (0 : ℝ)) r, (0 ≤ (θ a) 0 → θ a ∈ φ.target ∧
      chartInv q (θ a) ∈ N) ∧ (θ a ∈ chartSet q S → ∃ p ∈ ball (0 : Euc n) ρ, 0 ≤ p 0 ∧ G p = θ a) := by
    have h1 : Tendsto θ (𝓝 (0, 0)) (𝓝 (φ q)) := by
      have h2 := (θ.continuousAt h0θ).tendsto
      rwa [hθ0] at h2
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (h1.eventually hnear)
    exact ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun a ha => h2 (ball_subset_ball (min_le_left _ _) ha)⟩
  let B : Set (Euc n × ℝ) := ball ((0 : Euc n), (0 : ℝ)) r
  have hBs : B ⊆ θ.source := (ball_subset_ball hrρ).trans hρs
  have hB1 : ∀ a ∈ B, a.1 ∈ ball (0 : Euc n) ρ := fun a ha => by
    have h1 : dist a (0, 0) < r := ha
    rw [Prod.dist_eq] at h1
    exact ((le_max_left _ _).trans_lt h1).trans_le hrρ
  have hBp : ∀ a ∈ B, 0 ≤ a.1 0 → 0 ≤ (θ a) 0 := fun a ha h0 => by
    rw [hcoord]
    rcases h0.lt_or_eq with h1 | h1
    · exact ((hρ1 _ (hB1 a ha)).2.2.2 h1).le
    · exact ((hρ1 _ (hB1 a ha)).2.2.1 h1.symm).ge
  have hBn : ∀ a ∈ B, 0 ≤ (θ a) 0 → 0 ≤ a.1 0 := fun a ha h0 => not_lt.1 fun h1 => by
    rw [hcoord] at h0
    exact absurd ((hρ1 _ (hB1 a ha)).2.1 h1) (not_lt.2 h0)
  have hBz : ∀ a ∈ B, 0 ≤ a.1 0 → ((θ a) 0 = 0 ↔ a.1 0 = 0) := fun a ha h0 => by
    rw [hcoord]
    refine ⟨fun h1 => ?_, (hρ1 _ (hB1 a ha)).2.2.1⟩
    by_contra h2
    exact ((hρ1 _ (hB1 a ha)).2.2.2 (lt_of_le_of_ne h0 (Ne.symm h2))).ne' h1
  have hBS : ∀ a ∈ B, 0 ≤ a.1 0 → (θ a ∈ chartSet q S ↔ a.2 = 0) := fun a ha h0 => by
    constructor
    · intro h1
      obtain ⟨p, hp, hp0, hpa⟩ := (hrn a ha).2 h1
      have h2 : ((p, (0 : ℝ)) : Euc n × ℝ) ∈ θ.source := hρs (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt hp (by simpa using hρ))
      have h3 : θ (p, 0) = θ a := by rw [hθ]; simpa using hpa
      exact (congrArg Prod.snd (θ.injOn h2 (hBs ha) h3)).symm
    · intro h1
      rw [hθ, h1, zero_smul, add_zero]
      exact (hρ1 _ (hB1 a ha)).1 h0
  -- the parametrization of a neighborhood of `q` in the manifold
  let Λ : Euc n × ℝ → M := fun a => chartInv q (θ a)
  let A : Set (Euc n × ℝ) := B ∩ {a | 0 ≤ a.1 0}
  have hΛφ : ∀ a ∈ A, Λ a ∈ φ.source ∧ φ (Λ a) = θ a := fun a ha => by
    have h1 := ((hrn a ha.1).1 (hBp a ha.1 ha.2)).1
    exact ⟨φ.map_target h1, φ.right_inv h1⟩
  have hΛc : ContinuousOn Λ A := by
    refine (continuousOn_extChartAt_symm q).comp (θ.continuousOn.mono (inter_subset_left.trans hBs)) fun a ha => ?_
    exact ((hrn a ha.1).1 (hBp a ha.1 ha.2)).1
  have hΛi : InjOn Λ A := fun a ha b hb hab => by
    refine θ.injOn (hBs ha.1) (hBs hb.1) ?_
    rw [← (hΛφ a ha).2, ← (hΛφ b hb).2, hab]
  have hΛo : ∀ O : Set (Euc n × ℝ), IsOpen O → IsOpen (Λ '' (A ∩ O)) := by
    intro O hO
    have h1 : Λ '' (A ∩ O) = φ.source ∩ φ ⁻¹' (θ '' (B ∩ O)) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(hΛφ a ha.1).1, a, ⟨ha.1.1, ha.2⟩, (hΛφ a ha.1).2.symm⟩
      · rintro ⟨hy, a, ha, hay⟩
        have h2 : 0 ≤ (θ a) 0 := by rw [hay]; exact boundaryCoord_nonneg (n := n) q hy
        refine ⟨a, ⟨⟨ha.1, hBn a ha.1 h2⟩, ha.2⟩, ?_⟩
        change φ.symm (θ a) = y
        rw [hay]
        exact φ.left_inv hy
    rw [h1]
    exact (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q)
      (θ.isOpen_image_of_subset_source (isOpen_ball.inter hO) (inter_subset_left.trans hBs))
  have hΛS : ∀ a ∈ A, (Λ a ∈ S ↔ a.2 = 0) := fun a ha => by
    rw [← hBS a ha.1 ha.2]
    exact ⟨fun h => ⟨((hrn a ha.1).1 (hBp a ha.1 ha.2)).1, h⟩, fun h => h.2⟩
  have hΛD : ∀ a ∈ A, (Λ a ∈ (𝓡∂ (n + 1)).boundary M ↔ a.1 0 = 0) := fun a ha => by
    rw [mem_boundary_iff (hΛφ a ha).1, ← hBz a ha.1 ha.2, ← hφ, (hΛφ a ha).2]
  have hconvA : Convex ℝ A := (convex_ball _ _).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).comp
      (ContinuousLinearMap.fst ℝ (Euc n) ℝ)).toLinearMap))
  have hpre : ∀ O : Set (Euc n × ℝ), Convex ℝ O → IsPreconnected (Λ '' (A ∩ O)) := fun O hO =>
    (hconvA.inter hO).isPreconnected.image _ (hΛc.mono inter_subset_left)
  have hconvp : Convex ℝ {a : Euc n × ℝ | 0 < a.2} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ (Euc n) ℝ)
  have hconvn : Convex ℝ {a : Euc n × ℝ | a.2 < 0} :=
    (convex_Iio (0 : ℝ)).linear_preimage (LinearMap.snd ℝ (Euc n) ℝ)
  have hconvi : Convex ℝ {a : Euc n × ℝ | 0 < a.1 0} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).comp
      (ContinuousLinearMap.fst ℝ (Euc n) ℝ)).toLinearMap)
  have hdiff : ∀ O : Set (Euc n × ℝ), Λ '' (A ∩ O) \ (𝓡∂ (n + 1)).boundary M = Λ '' (A ∩ (O ∩ {a | 0 < a.1 0})) := by
    intro O
    ext y
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h1⟩
      exact ⟨a, ⟨ha.1, ha.2, lt_of_le_of_ne ha.1.2 fun h2 => h1 ((hΛD a ha.1).2 h2.symm)⟩, rfl⟩
    · rintro ⟨a, ⟨ha, haO, h1⟩, rfl⟩
      exact ⟨⟨a, ⟨ha, haO⟩, rfl⟩, fun h2 => (show 0 < a.1 0 from h1).ne' ((hΛD a ha).1 h2)⟩
  have hclos : ∀ s : ℝ, s ≠ 0 → ∀ a ∈ A, a.2 = 0 → Λ a ∈ closure (Λ '' (A ∩ {b | 0 < b.2 * s})) := by
    intro s hs a ha ha2
    have h1 : Continuous fun t : ℝ => ((a.1, t * s) : Euc n × ℝ) := by fun_prop
    have h2 : Tendsto (fun t : ℝ => ((a.1, t * s) : Euc n × ℝ)) (𝓝[>] 0) (𝓝 a) := by
      have h3 := h1.tendsto 0
      have h4 : ((a.1, (0 : ℝ) * s) : Euc n × ℝ) = a := Prod.ext rfl (by rw [zero_mul]; exact ha2.symm)
      rw [h4] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((a.1, t * s) : Euc n × ℝ) ∈ A ∩ {b | 0 < b.2 * s} := by
      filter_upwards [h2.eventually (isOpen_ball.mem_nhds ha.1), self_mem_nhdsWithin] with t h4 (h5 : 0 < t)
      refine ⟨⟨h4, ha.2⟩, ?_⟩
      change 0 < t * s * s
      rw [mul_assoc]
      exact mul_pos h5 (mul_self_pos.2 hs)
    have h4 : Tendsto (fun t : ℝ => Λ (a.1, t * s)) (𝓝[>] 0) (𝓝 (Λ a)) :=
      (hΛc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, h3.mono fun t ht => ht.1⟩)
    exact mem_closure_of_tendsto h4 (h3.mono fun t ht => ⟨_, ht, rfl⟩)
  have h0A : ((0 : Euc n), (0 : ℝ)) ∈ A := ⟨mem_ball_self hr, by simp⟩
  have hsnd : Continuous fun a : Euc n × ℝ => a.2 := continuous_snd
  refine ⟨Λ '' (A ∩ univ), Λ '' (A ∩ {a | 0 < a.2}), Λ '' (A ∩ {a | a.2 < 0}), ⟨hΛo _ isOpen_univ,
    hΛo _ (isOpen_lt continuous_const hsnd), hΛo _ (isOpen_lt hsnd continuous_const), ?_, ?_, ?_, ?_⟩, hpre _ hconvp, hpre _ hconvn,
    by rw [hdiff]; exact hpre _ (hconvp.inter hconvi), by rw [hdiff]; exact hpre _ (hconvn.inter hconvi),
    ⟨(0, 0), ⟨h0A, mem_univ _⟩, ?_⟩, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨ha, h1⟩, rfl⟩ ⟨b, ⟨hb, h2⟩, hab⟩
    have h3 := hΛi hb ha hab
    rw [h3] at h2
    exact lt_asymm (show 0 < a.2 from h1) h2
  · ext y
    constructor
    · rintro (⟨a, ⟨ha, h1⟩, rfl⟩ | ⟨a, ⟨ha, h1⟩, rfl⟩)
      · exact ⟨⟨a, ⟨ha, mem_univ _⟩, rfl⟩, fun h2 => (show 0 < a.2 from h1).ne' ((hΛS a ha).1 h2)⟩
      · exact ⟨⟨a, ⟨ha, mem_univ _⟩, rfl⟩, fun h2 => (show a.2 < 0 from h1).ne ((hΛS a ha).1 h2)⟩
    · rintro ⟨⟨a, ⟨ha, -⟩, rfl⟩, h1⟩
      rcases lt_or_gt_of_ne fun h2 => h1 ((hΛS a ha).2 h2) with h2 | h2
      · exact Or.inr ⟨a, ⟨ha, h2⟩, rfl⟩
      · exact Or.inl ⟨a, ⟨ha, h2⟩, rfl⟩
  · rintro _ ⟨⟨a, ⟨ha, -⟩, rfl⟩, h1⟩
    refine closure_mono (image_mono (inter_subset_inter_right _ ?_)) (hclos 1 one_ne_zero a ha ((hΛS a ha).1 h1))
    intro b (hb : 0 < b.2 * 1)
    rwa [mul_one] at hb
  · rintro _ ⟨⟨a, ⟨ha, -⟩, rfl⟩, h1⟩
    refine closure_mono (image_mono (inter_subset_inter_right _ ?_)) (hclos (-1) (by norm_num) a ha ((hΛS a ha).1 h1))
    intro b (hb : 0 < b.2 * -1)
    change b.2 < 0
    linarith
  · change φ.symm (θ (0, 0)) = q
    rw [hθ0]
    exact φ.left_inv hqs
  · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩
    exact ((hrn a ha.1).1 (hBp a ha.1 ha.2)).2

/-- A sign that changes exactly across `S` takes at a point of the regular boundary one value on each side. -/
theorem IsCrossingSign.change_edge [NeZero n] {S W : Set M} {σ : M → ℤˣ}
    (h : IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) W σ) {q : M} (hqW : q ∈ W) (hq : q ∈ regBoundary n S)
    {N : Set M} (hN : N ∈ 𝓝 q) :
    ∃ Q P R, IsBox S Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧ q ∈ Q ∧ Q ⊆ N ∧
      ∃ ε : ℤˣ, ∀ y ∈ Q, y ∉ (𝓡∂ (n + 1)).boundary M → y ∉ S → σ y = ε * boxSign P y := by
  have hint : IsOpen ((𝓡∂ (n + 1)).boundary M)ᶜ :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  obtain ⟨U, hU, hqU, hUreg⟩ := exists_isOpen_inter_subset_reg n (S := S) (Or.inr hq)
  obtain ⟨Q, P, R, hbox, hP, hR, hPi, hRi, hqQ, hQN⟩ :=
    exists_box_of_regBoundary hq (inter_mem hN (inter_mem (h.isOpen.mem_nhds hqW) (hU.mem_nhds hqU)))
  have hPQ : ∀ y ∈ P, y ∈ Q \ S := fun y hy => by rw [← hbox.union]; exact Or.inl hy
  have hRQ : ∀ y ∈ R, y ∈ Q \ S := fun y hy => by rw [← hbox.union]; exact Or.inr hy
  have hcont : ∀ D ⊆ Q \ S, ContinuousOn σ (D \ (𝓡∂ (n + 1)).boundary M) := fun D hD y hy => by
    have h1 : ContinuousAt (fun _ : M => σ y) y := continuousAt_const
    exact (h1.congr ((h.const y (hQN (hD hy.1).1).2.1 hy.2 (hD hy.1).2).mono fun w hw => hw.symm)).continuousWithinAt
  -- an interior point of the hypersurface nearby
  obtain ⟨q', hq'Q, hq'S, hq'b⟩ := mem_closure_iff.1 (regBoundary_subset_closure (n := n) S hq) Q hbox.isOpen hqQ
  have hq'A : q' ∉ sing n S := fun h1 => h1.2 (hUreg ⟨hq'S, (hQN hq'Q).2.2⟩)
  obtain ⟨Q', P', R', hbox', hP', hR', hq'Q', hQ', ε', hε'⟩ := h.change q' (hQN hq'Q).2.1 hq'b hq'S hq'A
    (Q ∩ ((𝓡∂ (n + 1)).boundary M)ᶜ) (inter_mem (hbox.isOpen.mem_nhds hq'Q) (hint.mem_nhds hq'b))
  obtain ⟨δ, hδ⟩ := hbox.boxSign_eq hbox' hP' hR' (fun w hw => (hQ' hw).1) ⟨hq'Q', hq'S⟩
  have hval : ∀ w ∈ Q', w ∉ S → σ w = ε' * δ * boxSign P w := fun w hw hwS => by
    rw [hε' w hw hwS, hδ w hw hwS, mul_assoc ε' δ, ← mul_assoc δ δ, Int.units_mul_self, one_mul]
  obtain ⟨w₁, hw₁Q, hw₁⟩ := mem_closure_iff.1 (hbox.mem_left q' ⟨hq'Q, hq'S⟩) Q' hbox'.isOpen hq'Q'
  obtain ⟨w₂, hw₂Q, hw₂⟩ := mem_closure_iff.1 (hbox.mem_right q' ⟨hq'Q, hq'S⟩) Q' hbox'.isOpen hq'Q'
  have hPs : ∀ y ∈ P, boxSign P y = 1 := fun y hy => if_pos hy
  have hRs : ∀ y ∈ R, boxSign P y = -1 := fun y hy => if_neg fun h1 => disjoint_left.1 hbox.disjoint h1 hy
  refine ⟨Q, P, R, hbox, hP, hR, hqQ, fun y hy => (hQN hy).1, ε' * δ, fun y hy hyb hyS => ?_⟩
  have hy' : y ∈ P ∪ R := by rw [hbox.union]; exact ⟨hy, hyS⟩
  rcases hy' with h1 | h1
  · rw [hPi.constant (hcont P hPQ) ⟨h1, hyb⟩ ⟨hw₁, (hQ' hw₁Q).2⟩, hval w₁ hw₁Q (hPQ w₁ hw₁).2, hPs y h1, hPs w₁ hw₁]
  · rw [hRi.constant (hcont R hRQ) ⟨h1, hyb⟩ ⟨hw₂, (hQ' hw₂Q).2⟩, hval w₂ hw₂Q (hRQ w₂ hw₂).2, hRs y h1, hRs w₂ hw₂]

end FreeBoundaryYau
