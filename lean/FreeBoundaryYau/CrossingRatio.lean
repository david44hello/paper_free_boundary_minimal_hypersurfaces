-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.CrossingSign

/-!
# Two signs that change across the same hypersurface agree up to a constant factor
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

/-- An open convex set without a null set of dimension `n - 1` is connected, and it is dense in the convex set. -/
theorem convex_diff_null {n : ℕ} (hn : 1 ≤ n) {C Z : Set (Euc (n + 1))} (hC : Convex ℝ C) (hCo : IsOpen C) (hCne : C.Nonempty)
    (hZ : μH[(n : ℝ) - 1] Z = 0) : IsPreconnected (C \ Z) ∧ ∀ z ∈ C, ∀ N ∈ 𝓝 z, (N ∩ (C \ Z)).Nonempty := by
  obtain ⟨p, hp⟩ : (C \ Z).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have h1 : volume C = 0 := by
      refine measure_mono_null ?_ (volume_cone_zero hn hZ 0 0)
      intro w hw
      exact ⟨w, h hw, 0, 1, by simp⟩
    exact (hCo.measure_pos volume hCne).ne' h1
  have hstar : ∀ z ∈ C, ∀ N ∈ 𝓝 z, (N ∩ (C ∩ starPart C Z p)).Nonempty := by
    intro z hz N hN
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hCo.mem_nhds hz))
    obtain ⟨w, hw, hws⟩ := (starPart_inter hn hC hZ hp (convex_ball z r) isOpen_ball (fun w hw => (hball hw).2)
      ⟨z, mem_ball_self hr⟩).1
    exact ⟨w, (hball hw).1, (hball hw).2, hws⟩
  refine ⟨?_, fun z hz N hN => ?_⟩
  · refine (starPart_inter hn hC hZ hp hC hCo subset_rfl hCne).2.subset_closure (fun w hw => starPart_subset p hw.2)
      fun z hz => mem_closure_iff_nhds.2 (hstar z hz.1)
  · obtain ⟨w, hw, -, hws⟩ := hstar z hz N hN
    exact ⟨w, hw, starPart_subset p hws⟩

/-- A function that is constant near every point of a connected set, up to a thin set, has one constant there. -/
theorem exists_const_of_eventually {X : Type*} [TopologicalSpace X] {E Ω : Set X} {ρ : X → ℤˣ} (hE : IsPreconnected E)
    (hΩ : ∀ q ∈ E, (𝓝[Ω] q).NeBot) (h : ∀ q ∈ E, ∃ c : ℤˣ, ∀ᶠ w in 𝓝[Ω] q, ρ w = c) :
    ∃ c : ℤˣ, ∀ q ∈ E, ∀ᶠ w in 𝓝[Ω] q, ρ w = c := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨1, fun q hq => absurd hq (notMem_empty q)⟩
  choose! c hc using h
  have hcont : ContinuousOn c E := by
    intro q hq
    have h1 : ∀ᶠ y in 𝓝[E] q, c y = c q := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_nhds_nhdsWithin.2 (hc q hq))] with y hy h2
      haveI := hΩ y hy
      obtain ⟨w, h3, h4⟩ := ((hc y hy).and h2).exists
      rw [← h3, h4]
    have h2 : ContinuousWithinAt (fun _ : X => c q) E q := continuousWithinAt_const
    exact h2.congr_of_eventuallyEq h1 rfl
  refine ⟨c a, fun q hq => ?_⟩
  rw [← hE.constant hcont hq ha]
  exact hc q hq

private theorem interior_of_chart {y : M} {z : Euc (n + 1)} (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) y).target) (hz0 : 0 < z 0) :
    chartInv y z ∉ (𝓡∂ (n + 1)).boundary M := fun h => by
  have h1 := (mem_boundary_iff ((extChartAt (𝓡∂ (n + 1)) y).map_target hz)).1 h
  have h2 : extChartAt (𝓡∂ (n + 1)) y (chartInv y z) = z := (extChartAt (𝓡∂ (n + 1)) y).right_inv hz
  change (extChartAt (𝓡∂ (n + 1)) y (chartInv y z)) 0 = 0 at h1
  rw [h2] at h1
  exact hz0.ne' h1

/-- The interior points outside `S` are dense. -/
theorem neBot_nhdsWithin_compl [NeZero n] {S : Set M} (hS : IsClosed S) (hsing : μH[(n : ℝ) - 1] (sing n S) = 0) (y : M) :
    (𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S}] y).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun O hO => ?_)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hint : IsOpen ((𝓡∂ (n + 1)).boundary M)ᶜ :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  obtain ⟨r₀, s, hs⟩ := exists_isChartSign hS hsing y
  have hcs := hs.isCrossingSign
  have hyW : y ∈ chartBall (n := n) y r₀ := ⟨mem_extChartAt_source y, mem_ball_self hs.pos⟩
  obtain ⟨O', hO'O, hO', hyO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨r, hr, hCt, hCO, hC, hCne, hCo, hZ⟩ :=
    exists_good_halfBall hn hsing (inter_mem (hO'.mem_nhds hyO') (hcs.isOpen.mem_nhds hyW))
  obtain ⟨z₀, hz₀⟩ := hCne
  obtain ⟨z, -, hzC, hzZ⟩ := (convex_diff_null hn hC hCo ⟨z₀, hz₀⟩ hZ).2 z₀ hz₀ univ univ_mem
  have hqb := interior_of_chart (hCt hzC) hzC.2
  have hqO := hCO z hzC
  by_cases hqS : chartInv y z ∈ S
  · have hqA : chartInv y z ∉ sing n S := fun h => hzZ ⟨⟨hCt hzC, h⟩, hzC⟩
    obtain ⟨Q, P, R, hbox, -, -, hqQ, hQN, -⟩ := hcs.change _ hqO.2 hqb hqS hqA _
      (inter_mem (hO'.mem_nhds hqO.1) (hint.mem_nhds hqb))
    obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨_, hbox.mem_left _ ⟨hqQ, hqS⟩⟩
    have h1 : w ∈ Q \ S := by rw [← hbox.union]; exact Or.inl hw
    exact ⟨w, hO'O (hQN h1.1).1, (hQN h1.1).2, h1.2⟩
  · exact ⟨_, hO'O hqO.1, hqb, hqS⟩

/-- Two signs that change exactly across `S` agree near every point up to a constant factor. -/
theorem IsCrossingSign.exists_ratio [NeZero n] {S : Set M} (hS : IsClosed S) (hsing : μH[(n : ℝ) - 1] (sing n S) = 0)
    {W W' : Set M} {σ σ' : M → ℤˣ} (h : IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) W σ)
    (h' : IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) W' σ') {y : M} (hy : y ∈ W) (hy' : y ∈ W') :
    ∃ c : ℤˣ, ∀ᶠ q in 𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S}] y, σ q = c * σ' q := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨r, hr, hCt, hCO, hC, hCne, hCo, hZ⟩ :=
    exists_good_halfBall hn hsing (inter_mem (h.isOpen.mem_nhds hy) (h'.isOpen.mem_nhds hy'))
  let C := halfBall (n := n) y r
  let Z := chartSet y (sing n S) ∩ C
  let E : Set M := chartInv y '' (C \ Z)
  have hE : IsPreconnected E := by
    refine (convex_diff_null hn hC hCo hCne hZ).1.image _ ?_
    exact (continuousOn_extChartAt_symm y).mono fun z hz => hCt hz.1
  -- the product of the signs is constant near every point of `E`
  obtain ⟨c, hc⟩ := exists_const_of_eventually (Ω := {q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S}) (ρ := fun w => σ w * σ' w) hE
    (fun q _ => neBot_nhdsWithin_compl hS hsing q) (by
      rintro _ ⟨z, ⟨hzC, hzZ⟩, rfl⟩
      have hqb := interior_of_chart (hCt hzC) hzC.2
      have hqA : chartInv y z ∉ sing n S := fun h => hzZ ⟨⟨hCt hzC, h⟩, hzC⟩
      obtain ⟨hqW, hqW'⟩ := hCO z hzC
      by_cases hqS : chartInv y z ∈ S
      · obtain ⟨Q, P, R, hbox, -, -, hqQ, -, ε, hε⟩ := h.change _ hqW hqb hqS hqA univ univ_mem
        obtain ⟨Q', P', R', hbox', hP', hR', hqQ', hQQ', ε', hε'⟩ :=
          h'.change _ hqW' hqb hqS hqA Q (hbox.isOpen.mem_nhds hqQ)
        obtain ⟨δ, hδ⟩ := hbox.boxSign_eq hbox' hP' hR' hQQ' ⟨hqQ', hqS⟩
        refine ⟨ε * δ * ε', ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hbox'.isOpen.mem_nhds hqQ')] with w hw hwQ
        rw [hε w (hQQ' hwQ) hw.2, hε' w hwQ hw.2, hδ w hwQ hw.2]
        have h1 : boxSign P' w * boxSign P' w = 1 := Int.units_mul_self _
        calc ε * (δ * boxSign P' w) * (ε' * boxSign P' w) = ε * δ * ε' * (boxSign P' w * boxSign P' w) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
          _ = _ := by rw [h1, mul_one]
      · refine ⟨σ (chartInv y z) * σ' (chartInv y z), ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h.const _ hqW hqb hqS),
          mem_nhdsWithin_of_mem_nhds (h'.const _ hqW' hqb hqS)] with w h1 h2
        rw [h1, h2])
  refine ⟨c, ?_⟩
  have hsrc : (extChartAt (𝓡∂ (n + 1)) y).source ∈ 𝓝 y := (isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y)
  have hball : ∀ᶠ w in 𝓝 y, extChartAt (𝓡∂ (n + 1)) y w ∈ ball (extChartAt (𝓡∂ (n + 1)) y y) r :=
    ((continuousOn_extChartAt y).continuousAt hsrc).eventually (ball_mem_nhds _ hr)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsrc, mem_nhdsWithin_of_mem_nhds hball] with w hw hws hwb
  have h0 : 0 < (extChartAt (𝓡∂ (n + 1)) y w) 0 :=
    lt_of_le_of_ne (boundaryCoord_nonneg (n := n) y hws) fun h1 => hw.1 ((mem_boundary_iff hws).2 h1.symm)
  have hinv : chartInv y (extChartAt (𝓡∂ (n + 1)) y w) = w := (extChartAt (𝓡∂ (n + 1)) y).left_inv hws
  have hwE : w ∈ E := by
    refine ⟨_, ⟨⟨hwb, h0⟩, fun h1 => ?_⟩, hinv⟩
    have h2 := h1.1.2
    rw [hinv] at h2
    exact hw.2 h2.1
  have h1 : σ w * σ' w = c := (hc w hwE).self_of_nhdsWithin hw
  rw [← h1, mul_assoc, Int.units_mul_self, mul_one]

/-- A sign that changes exactly across `S` is constant near every point outside `S`, also at the boundary of the manifold. -/
theorem IsCrossingSign.exists_const [NeZero n] {S : Set M} (hS : IsClosed S) (hsing : μH[(n : ℝ) - 1] (sing n S) = 0)
    {W : Set M} {σ : M → ℤˣ} (h : IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) W σ) {y : M} (hy : y ∈ W) (hyS : y ∉ S) :
    ∃ c : ℤˣ, ∀ᶠ q in 𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S}] y, σ q = c := by
  have h' : IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) Sᶜ (fun _ => 1) :=
    ⟨hS.isOpen_compl, fun _ _ _ _ => Eventually.of_forall fun _ => rfl, fun q hq _ hqS => absurd hqS hq⟩
  obtain ⟨c, hc⟩ := h.exists_ratio hS hsing h' hy hyS
  exact ⟨c, hc.mono fun q hq => by rw [hq, mul_one]⟩

end FreeBoundaryYau
