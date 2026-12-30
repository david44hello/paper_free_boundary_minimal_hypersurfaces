-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.EdgeBox

/-!
# The proper side and the pinched side of a hypersurface at a touching point

Where a hypersurface touches the boundary of the manifold from inside, the side away from the boundary is connected and reaches every
point of the hypersurface nearby.  The pinched side between the hypersurface and the boundary can be empty or have many components.  A sign
that changes exactly across the hypersurface takes one value on the proper side and the opposite value on the whole pinched side.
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

/-- **The sides at a touching point** of the regular part.  The side `P` is connected, and its closure contains all points of `S` in the neighborhood
`Q`.  The sign has one value on the interior points of `P` and the opposite value on those of the pinched side `R`. -/
theorem IsCrossingSign.change_touch [NeZero n] {S W : Set M} {σ : M → ℤˣ}
    (h : IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) W σ) {q : M} (hqW : q ∈ W) (hq : q ∈ regInterior n S)
    (hqb : q ∈ (𝓡∂ (n + 1)).boundary M) {N : Set M} (hN : N ∈ 𝓝 q) :
    ∃ Q P R : Set M, IsOpen Q ∧ IsOpen P ∧ IsOpen R ∧ IsPreconnected P ∧ Disjoint P R ∧ P ∪ R = Q \ S ∧
      (∀ y ∈ Q ∩ S, y ∈ closure P) ∧ q ∈ Q ∧ Q ⊆ N ∧
      ∃ ε : ℤˣ, ∀ y ∈ Q, y ∉ (𝓡∂ (n + 1)).boundary M → y ∉ S → σ y = ε * boxSign P y := by
  have hint : IsOpen ((𝓡∂ (n + 1)).boundary M)ᶜ :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  obtain ⟨U, hU, hqU, hUreg⟩ := exists_isOpen_inter_subset_reg n (S := S) (Or.inl hq)
  have hN' : N ∩ (W ∩ U) ∈ 𝓝 q := inter_mem hN (inter_mem (h.isOpen.mem_nhds hqW) (hU.mem_nhds hqU))
  set φ := extChartAt (𝓡∂ (n + 1)) q with hφ
  have hqs : q ∈ φ.source := mem_extChartAt_source q
  obtain ⟨G, hG⟩ := hq.2.1.exists_param hqs
  have hz0 : (φ q) 0 = 0 := (mem_boundary_iff hqs).1 hqb
  set e : Euc (n + 1) := EuclideanSpace.single 0 1 with he
  have he0 : e 0 = 1 := by simp [he]
  have hnn : ∀ z ∈ chartSet q S, 0 ≤ z 0 := fun z hz => by
    have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) q hz.1
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  have hetr : ∀ p, fderiv ℝ G 0 p ≠ e := fun p hp => by
    have hd : HasFDerivAt (fun y => (G y) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp (fderiv ℝ G 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp 0 (hG.contDiff.differentiableAt (by simp)).hasFDerivAt
    have hmin : IsLocalMin (fun y => (G y) 0) 0 := by
      filter_upwards [hG.mem] with y hy
      simp only [hG.zero, ← hφ, hz0]
      exact hnn _ hy
    have h2 : (fderiv ℝ G 0 p) 0 = 0 := congrArg (fun T => T p) (hmin.hasFDerivAt_eq_zero hd)
    rw [hp, he0] at h2
    exact one_ne_zero h2
  obtain ⟨θ, h0θ, hθ⟩ := exists_sheet_homeo hG.contDiff hG.injective hetr
  have hθ0 : θ (0, 0) = φ q := by rw [hθ]; simp [hG.zero, hφ]
  have hcoord : ∀ a, (θ a) 0 = (G a.1) 0 + a.2 := fun a => by
    rw [hθ]; change (G a.1) 0 + a.2 * e 0 = _; rw [he0]; ring
  -- a radius for which everything holds
  obtain ⟨ρ, hρ, hρs, hρ1⟩ : ∃ ρ > 0, ball ((0 : Euc n), (0 : ℝ)) ρ ⊆ θ.source ∧ ∀ p ∈ ball (0 : Euc n) ρ, G p ∈ chartSet q S := by
    obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.mem_nhds_iff.1 (θ.open_source.mem_nhds h0θ)
    obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.mem_nhds_iff.1 hG.mem
    exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (ball_subset_ball (min_le_left _ _)).trans h1, fun p hp =>
      h2 (ball_subset_ball (min_le_right _ _) hp)⟩
  have hnear : ∀ᶠ z in 𝓝 (φ q), (0 ≤ z 0 → z ∈ φ.target ∧ chartInv q z ∈ N ∩ (W ∩ U)) ∧
      (z ∈ chartSet q S → ∃ p ∈ ball (0 : Euc n) ρ, G p = z) := by
    refine Filter.Eventually.and ?_ (by rw [hφ, ← hG.zero]; exact hG.surj _ (ball_mem_nhds _ hρ))
    have h1 : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] (φ q), z ∈ φ.target ∧ chartInv q z ∈ N ∩ (W ∩ U) := by
      have h3 : ∀ᶠ z in 𝓝[range (𝓡∂ (n + 1))] (φ q), z ∈ φ.target := extChartAt_target_mem_nhdsWithin q
      refine h3.and ?_
      have h2 : ContinuousWithinAt (chartInv q) φ.target (φ q) := continuousOn_extChartAt_symm q _ (φ.map_source hqs)
      have h4 : ContinuousWithinAt (chartInv q) (range (𝓡∂ (n + 1))) (φ q) :=
        h2.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin q)
      refine h4.eventually ?_
      have h5 : chartInv q (φ q) = q := φ.left_inv hqs
      rw [h5]
      exact hN'
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact eventually_nhdsWithin_iff.1 h1
  obtain ⟨r, hr, hrρ, hrn⟩ : ∃ r > 0, r ≤ ρ ∧ ∀ a ∈ ball ((0 : Euc n), (0 : ℝ)) r, (0 ≤ (θ a) 0 → θ a ∈ φ.target ∧
      chartInv q (θ a) ∈ N ∩ (W ∩ U)) ∧ (θ a ∈ chartSet q S → ∃ p ∈ ball (0 : Euc n) ρ, G p = θ a) := by
    have h1 : Tendsto θ (𝓝 (0, 0)) (𝓝 (φ q)) := by
      have h2 := (θ.continuousAt h0θ).tendsto
      rwa [hθ0] at h2
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (h1.eventually hnear)
    exact ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun a ha => h2 (ball_subset_ball (min_le_left _ _) ha)⟩
  let B : Set (Euc n × ℝ) := ball ((0 : Euc n), (0 : ℝ)) r
  have hBs : B ⊆ θ.source := (ball_subset_ball hrρ).trans hρs
  have hBm : ∀ a : Euc n × ℝ, a ∈ B ↔ ‖a.1‖ < r ∧ |a.2| < r := fun a => by
    change dist a (0, 0) < r ↔ _
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, sub_zero]
  have hB1 : ∀ a ∈ B, G a.1 ∈ chartSet q S := fun a ha =>
    hρ1 _ (mem_ball_zero_iff.2 (((hBm a).1 ha).1.trans_le hrρ))
  let Λ : Euc n × ℝ → M := fun a => chartInv q (θ a)
  let A : Set (Euc n × ℝ) := B ∩ {a | 0 ≤ (θ a) 0}
  have hΛφ : ∀ a ∈ A, Λ a ∈ φ.source ∧ φ (Λ a) = θ a := fun a ha => by
    have h1 := ((hrn a ha.1).1 ha.2).1
    exact ⟨φ.map_target h1, φ.right_inv h1⟩
  have hΛN : ∀ a ∈ A, Λ a ∈ N ∩ (W ∩ U) := fun a ha => ((hrn a ha.1).1 ha.2).2
  have hΛc : ContinuousOn Λ A := by
    refine (continuousOn_extChartAt_symm q).comp (θ.continuousOn.mono (inter_subset_left.trans hBs)) fun a ha => ?_
    exact ((hrn a ha.1).1 ha.2).1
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
        refine ⟨a, ⟨⟨ha.1, h2⟩, ha.2⟩, ?_⟩
        change φ.symm (θ a) = y
        rw [hay]
        exact φ.left_inv hy
    rw [h1]
    exact (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q)
      (θ.isOpen_image_of_subset_source (isOpen_ball.inter hO) (inter_subset_left.trans hBs))
  have hΛS : ∀ a ∈ A, (Λ a ∈ S ↔ a.2 = 0) := fun a ha => by
    constructor
    · intro h1
      obtain ⟨p, hp, hpa⟩ := (hrn a ha.1).2 ⟨((hrn a ha.1).1 ha.2).1, h1⟩
      have h2 : ((p, (0 : ℝ)) : Euc n × ℝ) ∈ θ.source := hρs (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt hp (by simpa using hρ))
      have h3 : θ (p, 0) = θ a := by rw [hθ]; simpa using hpa
      exact (congrArg Prod.snd (θ.injOn h2 (hBs ha.1) h3)).symm
    · intro h1
      have h2 : θ a = G a.1 := by rw [hθ, h1, zero_smul, add_zero]
      change chartInv q (θ a) ∈ S
      rw [h2]
      exact (hB1 a ha.1).2
  have hΛD : ∀ a ∈ A, (Λ a ∈ (𝓡∂ (n + 1)).boundary M ↔ (θ a) 0 = 0) := fun a ha => by
    rw [mem_boundary_iff (hΛφ a ha).1, ← hφ, (hΛφ a ha).2]
  have hup : ∀ a ∈ B, 0 < a.2 → a ∈ A ∧ 0 < (θ a) 0 := fun a ha h1 => by
    have h2 := hnn _ (hB1 a ha)
    have h3 : 0 < (θ a) 0 := by rw [hcoord]; linarith
    exact ⟨⟨ha, h3.le⟩, h3⟩
  have hsnd : Continuous fun a : Euc n × ℝ => a.2 := continuous_snd
  set P := Λ '' (A ∩ {a | 0 < a.2}) with hPdef
  set R := Λ '' (A ∩ {a | a.2 < 0}) with hRdef
  set Q := Λ '' (A ∩ univ) with hQdef
  have hPo : IsOpen P := hΛo _ (isOpen_lt continuous_const hsnd)
  have hRo : IsOpen R := hΛo _ (isOpen_lt hsnd continuous_const)
  have hQo : IsOpen Q := hΛo _ isOpen_univ
  have hPc : IsPreconnected P := by
    have h1 : A ∩ {a | 0 < a.2} = B ∩ {a | 0 < a.2} := by
      ext a
      exact ⟨fun ha => ⟨ha.1.1, ha.2⟩, fun ha => ⟨(hup a ha.1 ha.2).1, ha.2⟩⟩
    rw [hPdef, h1]
    refine ((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ (Euc n) ℝ))).isPreconnected.image _ ?_
    exact hΛc.mono fun a ha => (hup a ha.1 ha.2).1
  have hPR : Disjoint P R := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨ha, h1⟩, rfl⟩ ⟨b, ⟨hb, h2⟩, hab⟩
    have h3 := hΛi hb ha hab
    rw [h3] at h2
    exact lt_asymm (show 0 < a.2 from h1) h2
  have hun : P ∪ R = Q \ S := by
    ext y
    constructor
    · rintro (⟨a, ⟨ha, h1⟩, rfl⟩ | ⟨a, ⟨ha, h1⟩, rfl⟩)
      · exact ⟨⟨a, ⟨ha, mem_univ _⟩, rfl⟩, fun h2 => (show 0 < a.2 from h1).ne' ((hΛS a ha).1 h2)⟩
      · exact ⟨⟨a, ⟨ha, mem_univ _⟩, rfl⟩, fun h2 => (show a.2 < 0 from h1).ne ((hΛS a ha).1 h2)⟩
    · rintro ⟨⟨a, ⟨ha, -⟩, rfl⟩, h1⟩
      rcases lt_or_gt_of_ne fun h2 => h1 ((hΛS a ha).2 h2) with h2 | h2
      · exact Or.inr ⟨a, ⟨ha, h2⟩, rfl⟩
      · exact Or.inl ⟨a, ⟨ha, h2⟩, rfl⟩
  -- vertical lines
  have hline : ∀ p s, ((p, s) : Euc n × ℝ) ∈ A → ContinuousWithinAt (fun t : ℝ => Λ (p, t)) {t | ((p, t) : Euc n × ℝ) ∈ A} s :=
    fun p s hs => ContinuousWithinAt.comp (g := Λ) (hΛc _ hs) (by fun_prop : Continuous fun t : ℝ => ((p, t) : Euc n × ℝ)).continuousWithinAt
      fun t ht => ht
  have habove : ∀ a ∈ A, a.2 = 0 → Λ a ∈ closure P := by
    rintro ⟨p, s⟩ ha (rfl : s = 0)
    have h1 := (hBm _).1 ha.1
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((p, t) : Euc n × ℝ) ∈ A ∧ 0 < t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t (ht : 0 < t) (ht' : t < r)
      exact ⟨(hup (p, t) ((hBm _).2 ⟨h1.1, by rw [abs_of_pos ht]; exact ht'⟩) ht).1, ht⟩
    have h3 : Tendsto (fun t : ℝ => Λ (p, t)) (𝓝[>] 0) (𝓝 (Λ (p, 0))) :=
      (hline p 0 ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, h2.mono fun t ht => ht.1⟩)
    exact mem_closure_of_tendsto h3 (h2.mono fun t ht => ⟨_, ⟨ht.1, ht.2⟩, rfl⟩)
  -- below an interior point of the hypersurface
  have hbelow : ∀ p, ((p, (0 : ℝ)) : Euc n × ℝ) ∈ A → 0 < (G p) 0 → ∀ᶠ t in 𝓝[<] (0 : ℝ), ((p, t) : Euc n × ℝ) ∈ A ∧
      0 < (θ (p, t)) 0 ∧ t < 0 := by
    intro p hp hp0
    have h1 := (hBm _).1 hp.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.2 hr)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.2 hp0))] with t (ht : t < 0) (ht' : -r < t) (ht'' : -(G p) 0 < t)
    have h2 : 0 < (θ (p, t)) 0 := by rw [hcoord]; change 0 < (G p) 0 + t; linarith
    exact ⟨⟨(hBm _).2 ⟨h1.1, by rw [abs_of_neg ht]; change -t < r; linarith⟩, h2.le⟩, h2, ht⟩
  have hbox : IsBox S (Q ∩ ((𝓡∂ (n + 1)).boundary M)ᶜ) P (R ∩ ((𝓡∂ (n + 1)).boundary M)ᶜ) := by
    refine ⟨hQo.inter hint, hPo, hRo.inter hint, hPR.mono_right inter_subset_left, ?_, ?_, ?_⟩
    · have hPD : ∀ y ∈ P, y ∉ (𝓡∂ (n + 1)).boundary M := by
        rintro _ ⟨a, ⟨ha, h1⟩, rfl⟩ h2
        exact (hup a ha.1 h1).2.ne' ((hΛD a ha).1 h2)
      ext y
      have h1 : y ∈ P ∪ R ↔ y ∈ Q \ S := by rw [hun]
      constructor
      · rintro (h2 | h2)
        · have h3 := h1.1 (Or.inl h2)
          exact ⟨⟨h3.1, hPD y h2⟩, h3.2⟩
        · have h3 := h1.1 (Or.inr h2.1)
          exact ⟨⟨h3.1, h2.2⟩, h3.2⟩
      · rintro ⟨⟨h2, h3⟩, h4⟩
        exact (h1.2 ⟨h2, h4⟩).imp id fun h5 => ⟨h5, h3⟩
    · rintro _ ⟨⟨⟨a, ⟨ha, -⟩, rfl⟩, -⟩, h1⟩
      exact habove a ha ((hΛS a ha).1 h1)
    · rintro _ ⟨⟨⟨⟨p, s⟩, ⟨ha, -⟩, rfl⟩, h2⟩, h1⟩
      obtain rfl : s = 0 := (hΛS _ ha).1 h1
      have hp0 : 0 < (G p) 0 := lt_of_le_of_ne (hnn _ (hB1 _ ha.1)) fun h3 => h2 ((hΛD _ ha).2 (by rw [hcoord, ← h3]; simp))
      have h4 := hbelow p ha hp0
      have h5 : Tendsto (fun t : ℝ => Λ (p, t)) (𝓝[<] 0) (𝓝 (Λ (p, 0))) :=
        (hline p 0 ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, h4.mono fun t ht => ht.1⟩)
      exact mem_closure_of_tendsto h5 (h4.mono fun t ht => ⟨⟨_, ⟨ht.1, ht.2.2⟩, rfl⟩, fun h6 => ht.2.1.ne' ((hΛD _ ht.1).1 h6)⟩)
  have h0A : ((0 : Euc n), (0 : ℝ)) ∈ A := ⟨mem_ball_self hr, by change 0 ≤ (θ (0, 0)) 0; rw [hθ0, hz0]⟩
  have hloc : ∀ a ∈ A, 0 < (θ a) 0 → a.2 ≠ 0 → ContinuousAt σ (Λ a) := fun a ha h1 h2 => by
    have h3 : ContinuousAt (fun _ : M => σ (Λ a)) (Λ a) := continuousAt_const
    exact h3.congr ((h.const (Λ a) (hΛN a ha).2.1 (fun h4 => h1.ne' ((hΛD a ha).1 h4)) fun h4 => h2 ((hΛS a ha).1 h4)).mono
      fun w hw => hw.symm)
  -- the value on the proper side
  obtain ⟨w₀, hw₀⟩ : P.Nonempty := closure_nonempty_iff.1 ⟨_, habove _ h0A rfl⟩
  have hσP : ∀ y ∈ P, σ y = σ w₀ := fun y hy => hPc.constant (by
    rintro _ ⟨a, ⟨ha, h1⟩, rfl⟩
    exact (hloc a ha (hup a ha.1 h1).2 (show 0 < a.2 from h1).ne').continuousWithinAt) hy hw₀
  have hPs : ∀ y ∈ P, boxSign P y = 1 := fun y hy => if_pos hy
  have hRs : ∀ y ∈ R, boxSign P y = -1 := fun y hy => if_neg fun h1 => disjoint_left.1 hPR h1 hy
  -- the value below an interior point of the hypersurface
  have hjump : ∀ p, ((p, (0 : ℝ)) : Euc n × ℝ) ∈ A → 0 < (G p) 0 → ∀ᶠ t in 𝓝[<] (0 : ℝ), σ (Λ (p, t)) = -σ w₀ := by
    intro p hp hp0
    have hqS : Λ (p, 0) ∈ S := (hΛS _ hp).2 rfl
    have hqD : Λ (p, 0) ∉ (𝓡∂ (n + 1)).boundary M := fun h1 => by
      have h2 := (hΛD _ hp).1 h1
      rw [hcoord] at h2
      change (G p) 0 + 0 = 0 at h2
      linarith
    have hqQ : Λ (p, 0) ∈ Q ∩ ((𝓡∂ (n + 1)).boundary M)ᶜ := ⟨⟨_, ⟨hp, mem_univ _⟩, rfl⟩, hqD⟩
    have hqA : Λ (p, 0) ∉ sing n S := fun h1 => h1.2 (hUreg ⟨hqS, (hΛN _ hp).2.2⟩)
    obtain ⟨Q', P', R', hbox', hP', hR', hqQ', hQ', ε', hε'⟩ := h.change _ (hΛN _ hp).2.1 hqD hqS hqA _ (hbox.isOpen.mem_nhds hqQ)
    obtain ⟨δ, hδ⟩ := hbox.boxSign_eq hbox' hP' hR' hQ' ⟨hqQ', hqS⟩
    have hval : ∀ w ∈ Q', w ∉ S → σ w = ε' * δ * boxSign P w := fun w hw hwS => by
      rw [hε' w hw hwS, hδ w hw hwS, mul_assoc ε' δ, ← mul_assoc δ δ, Int.units_mul_self, one_mul]
    obtain ⟨w₁, hw₁Q, hw₁⟩ := mem_closure_iff.1 (habove _ hp rfl) Q' hbox'.isOpen hqQ'
    have h1 : σ w₀ = ε' * δ := by
      have h2 : w₁ ∉ S := (show w₁ ∈ Q \ S by rw [← hun]; exact Or.inl hw₁).2
      rw [← hσP w₁ hw₁, hval w₁ hw₁Q h2, hPs w₁ hw₁, mul_one]
    have h4 := hbelow p hp hp0
    have h5 : Tendsto (fun t : ℝ => Λ (p, t)) (𝓝[<] 0) (𝓝 (Λ (p, 0))) :=
      (hline p 0 hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, h4.mono fun t ht => ht.1⟩)
    filter_upwards [h4, h5.eventually (hbox'.isOpen.mem_nhds hqQ')] with t ht ht'
    rw [hval _ ht' fun h6 => ht.2.2.ne ((hΛS _ ht.1).1 h6), hRs _ ⟨_, ⟨ht.1, ht.2.2⟩, rfl⟩, h1, mul_neg, mul_one]
  refine ⟨Q, P, R, hQo, hPo, hRo, hPc, hPR, hun, ?_, ⟨(0, 0), ⟨h0A, mem_univ _⟩, ?_⟩, ?_, σ w₀, ?_⟩
  · rintro _ ⟨⟨a, ⟨ha, -⟩, rfl⟩, h1⟩
    exact habove a ha ((hΛS a ha).1 h1)
  · change φ.symm (θ (0, 0)) = q
    rw [hθ0]
    exact φ.left_inv hqs
  · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩
    exact (hΛN a ha).1
  · rintro y hyQ hyb hyS
    have hy : y ∈ P ∪ R := by rw [hun]; exact ⟨hyQ, hyS⟩
    rcases hy with hy | hy
    · rw [hσP y hy, hPs y hy, mul_one]
    · rw [hRs y hy, mul_neg, mul_one]
      obtain ⟨⟨p, s⟩, ⟨ha, hs⟩, rfl⟩ := hy
      have hs0 : s < 0 := hs
      have h1 := (hBm _).1 ha.1
      have hθs : 0 < (G p) 0 + s := by
        have h2 : 0 ≤ (G p) 0 + s := by
          have h3 := ha.2
          change 0 ≤ (θ (p, s)) 0 at h3
          rwa [hcoord] at h3
        refine lt_of_le_of_ne h2 fun h3 => hyb ((hΛD _ ha).2 ?_)
        rw [hcoord]; exact h3.symm
      -- the line from the point up to the hypersurface
      have hin : ∀ t ∈ Icc s 0, ((p, t) : Euc n × ℝ) ∈ A ∧ 0 < (θ (p, t)) 0 := fun t ht => by
        have h2 : 0 < (θ (p, t)) 0 := by rw [hcoord]; change 0 < (G p) 0 + t; linarith [ht.1]
        refine ⟨⟨(hBm _).2 ⟨h1.1, ?_⟩, h2.le⟩, h2⟩
        have h3 : |s| < r := h1.2
        rw [abs_of_neg hs0] at h3
        change |t| < r
        rw [abs_of_nonpos ht.2]
        linarith [ht.1]
      have hconst : ∀ t ∈ Ico s 0, σ (Λ (p, t)) = σ (Λ (p, s)) := fun t ht =>
        isPreconnected_Ico.constant (f := fun t => σ (Λ (p, t))) (fun t ht => by
          have h2 := hin t ⟨ht.1, ht.2.le⟩
          have h3 : ContinuousWithinAt (fun t : ℝ => Λ (p, t)) (Ico s 0) t :=
            (hline p t h2.1).mono fun t' (ht' : t' ∈ Ico s 0) => (hin t' ⟨ht'.1, ht'.2.le⟩).1
          exact ContinuousAt.comp_continuousWithinAt (g := σ) (hloc _ h2.1 h2.2 ht.2.ne) h3) ht ⟨le_rfl, hs0⟩
      have h2 := hin 0 ⟨hs0.le, le_rfl⟩
      obtain ⟨t, h3, h4⟩ := ((hjump p h2.1 (by linarith)).and (Ico_mem_nhdsLT hs0)).exists
      rw [← hconst t h4, h3]

end FreeBoundaryYau
