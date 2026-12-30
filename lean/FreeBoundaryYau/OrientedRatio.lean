-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.TwoSided

/-!
# The unit normal to the positive side does not depend on the chart

If two signs in two charts differ near a point by a constant factor, the unit normals to their positive sides differ by the same
factor.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

/-- The one-sided directional derivative within a set. -/
theorem tendsto_slope_of_hasFDerivWithinAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} {s : Set E} {z u : E} (h : HasFDerivWithinAt f L s z)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • u ∈ s) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (z + t • u) - f z)) (𝓝[>] 0) (𝓝 (L u)) := by
  refine h.lim (l := 𝓝[>] (0 : ℝ)) (c := fun t : ℝ => t⁻¹) (d := fun t : ℝ => t • u) ?_ hs ?_
  · simpa using tendsto_add_smul_nhdsGT (0 : E) u
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

theorem extChartAt_zero_nonneg {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source) :
    0 ≤ (extChartAt (𝓡∂ (n + 1)) x q) 0 := by
  have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x ((extChartAt (𝓡∂ (n + 1)) x).map_source hq)
  rw [range_modelWithCornersEuclideanHalfSpace] at h1
  exact h1

/-- A line in a direction that leads into the manifold stays in the chart and in the interior for a short time. -/
theorem Inside.eventually_line {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source) {d : TangentSpace (𝓡∂ (n + 1)) q}
    (hd : Inside x q d) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < (extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d) 0 ∧
      extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d ∈ (extChartAt (𝓡∂ (n + 1)) x).target := by
  have h0 := extChartAt_zero_nonneg hq
  have hcoord : ∀ t : ℝ, (extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d) 0 =
      (extChartAt (𝓡∂ (n + 1)) x q) 0 + t * (chartVec x q d) 0 := fun t => rfl
  have hlim := tendsto_add_smul_nhdsGT (extChartAt (𝓡∂ (n + 1)) x q) (chartVec x q d)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d) 0 := by
    rcases hd with h | h
    · have hc : Continuous fun z : Euc (n + 1) => z 0 := by fun_prop
      exact (hc.continuousAt.tendsto.comp hlim).eventually (lt_mem_nhds h)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [hcoord]
      have := mul_pos ht h
      linarith
  have h2 : Tendsto (fun t : ℝ => extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d) (𝓝[>] 0)
      (𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) x q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
    filter_upwards [h1] with t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ht.le
  exact h1.and (h2.eventually (extChartAt_target_mem_nhdsWithin' hq))

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The direction of a line of one chart, seen in another chart. -/
theorem tendsto_transition {x x' q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (hq' : q ∈ (extChartAt (𝓡∂ (n + 1)) x').source) {d : TangentSpace (𝓡∂ (n + 1)) q} (hd : Inside x q d) :
    Tendsto (fun t : ℝ => t⁻¹ • (extChartAt (𝓡∂ (n + 1)) x'
        (chartInv x (extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d)) - extChartAt (𝓡∂ (n + 1)) x' q))
      (𝓝[>] 0) (𝓝 (chartVec x' q d)) := by
  set z := extChartAt (𝓡∂ (n + 1)) x q with hz
  have hzt : z ∈ (extChartAt (𝓡∂ (n + 1)) x).target := (extChartAt (𝓡∂ (n + 1)) x).map_source hq
  have hzq : chartInv x z = q := (extChartAt (𝓡∂ (n + 1)) x).left_inv hq
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (range (𝓡∂ (n + 1))) z
      (mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (range (𝓡∂ (n + 1))) z) :=
    (mdifferentiableWithinAt_extChartAt_symm hzt).hasMFDerivWithinAt
  have h2 : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x') (chartInv x z)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x') (chartInv x z)) := by
    refine (mdifferentiableAt_extChartAt ?_).hasMFDerivAt
    rw [hzq]
    rwa [extChartAt_source] at hq'
  have h3 := (h2.comp_hasMFDerivWithinAt z h1).hasFDerivWithinAt
  have h5 : ∀ p : M, p = q → ∀ e : Euc (n + 1),
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x') p : Euc (n + 1) →L[ℝ] Euc (n + 1)) e =
        chartVec x' q e := by
    rintro _ rfl e
    rfl
  have h6 : (mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (range (𝓡∂ (n + 1))) z :
      Euc (n + 1) →L[ℝ] Euc (n + 1)) (chartVec x q d) = d :=
    congrArg (fun T => T d) (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ (n + 1)) hq)
  obtain ⟨L, hL, hLu⟩ : ∃ L : Euc (n + 1) →L[ℝ] Euc (n + 1),
      HasFDerivWithinAt (extChartAt (𝓡∂ (n + 1)) x' ∘ chartInv x) L (range (𝓡∂ (n + 1))) z ∧
        L (chartVec x q d) = chartVec x' q d := by
    refine ⟨_, h3, ?_⟩
    refine Eq.trans ?_ (h5 _ hzq d)
    exact congrArg (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x') (chartInv x z) :
      Euc (n + 1) →L[ℝ] Euc (n + 1)) h6
  have h7 := tendsto_slope_of_hasFDerivWithinAt (u := chartVec x q d) hL (by
    filter_upwards [hd.eventually_line hq] with t ht
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ht.1.le)
  rw [hLu] at h7
  simp only [Function.comp_apply, hzq] at h7
  exact h7

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- A line in the direction of a normal vector leaves the hypersurface. -/
theorem eventually_line_not_mem {S : Set M} {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (h : q ∈ regInterior n S) {d : TangentSpace (𝓡∂ (n + 1)) q} (hd : ‖d‖ = 1)
    (hperp : ∀ w ∈ tangentPlane n S q, inner ℝ d w = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (𝓡∂ (n + 1)) x q + t • chartVec x q d ∉ chartSet x S := by
  obtain ⟨G, hG⟩ := h.2.1.exists_param hq
  obtain ⟨e, he⟩ := exists_not_mem_range (fderiv ℝ G 0)
  obtain ⟨f, Q, hQ, hzQ, -, hsm, hT, hde, -, htan, -, -⟩ := hG.exists_side he univ_mem univ_mem
  have hzq : chartInv x (extChartAt (𝓡∂ (n + 1)) x q) = q := (extChartAt (𝓡∂ (n + 1)) x).left_inv hq
  have hzT : extChartAt (𝓡∂ (n + 1)) x q ∈ chartSet x S :=
    ⟨(extChartAt (𝓡∂ (n + 1)) x).map_source hq, by rw [hzq]; exact h.1⟩
  have h1 := htan _ hzQ hzT
  rw [hzq] at h1
  have h2 : fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x q) (chartVec x q d) ≠ 0 := by
    intro h2
    obtain ⟨w, hw⟩ := (chartVec_bijective hq).2 e
    have h3 := chart_functional_eq h hd hperp _ h1 w
    rw [hw, h2, mul_zero] at h3
    exact (hde _ hzQ).ne' h3
  have h3 := (tendsto_add_smul_nhdsGT (extChartAt (𝓡∂ (n + 1)) x q) (chartVec x q d)).eventually (hQ.mem_nhds hzQ)
  have h4 : DifferentiableAt ℝ f (extChartAt (𝓡∂ (n + 1)) x q) := (hsm _ hzQ).differentiableAt (by simp)
  have h5 := (hT _ hzQ).1 hzT
  rcases lt_or_gt_of_ne h2 with h6 | h6
  · filter_upwards [h3, eventually_neg_of_fderiv h4 h5 h6] with t h7 h8 h9
    exact h8.ne ((hT _ h7).1 h9)
  · filter_upwards [h3, eventually_pos_of_fderiv h4 h5 h6] with t h7 h8 h9
    exact h8.ne' ((hT _ h7).1 h9)

/-- The values of two signs in the direction of a normal vector differ by the factor between the signs. -/
theorem Points.eq_mul {S : Set M} {x x' q : M} {s s' : Euc (n + 1) → ℤˣ}
    (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source) (hq' : q ∈ (extChartAt (𝓡∂ (n + 1)) x').source)
    (h : q ∈ regInterior n S) {d : TangentSpace (𝓡∂ (n + 1)) q} (hd : ‖d‖ = 1)
    (hperp : ∀ w ∈ tangentPlane n S q, inner ℝ d w = 0) (hin : Inside x q d) {δ δ' c : ℤˣ} (hs : Points x s q d δ)
    (hs' : Inside x' q d → Points x' s' q d δ')
    (hc : ∀ᶠ y in 𝓝[{y | y ∉ (𝓡∂ (n + 1)).boundary M ∧ y ∉ S}] q,
      s (extChartAt (𝓡∂ (n + 1)) x y) = c * s' (extChartAt (𝓡∂ (n + 1)) x' y)) : δ = c * δ' := by
  set z := extChartAt (𝓡∂ (n + 1)) x q with hz
  set z' := extChartAt (𝓡∂ (n + 1)) x' q with hz'
  set u := chartVec x q d with hu
  have hzt : z ∈ (extChartAt (𝓡∂ (n + 1)) x).target := (extChartAt (𝓡∂ (n + 1)) x).map_source hq
  have hzq : chartInv x z = q := (extChartAt (𝓡∂ (n + 1)) x).left_inv hq
  have hline := hin.eventually_line hq
  -- the line in the manifold
  have hγ : Tendsto (fun t : ℝ => chartInv x (z + t • u)) (𝓝[>] 0) (𝓝 q) := by
    have h1 : ContinuousWithinAt (chartInv x) (extChartAt (𝓡∂ (n + 1)) x).target z :=
      continuousOn_extChartAt_symm x z hzt
    have h2 : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝[(extChartAt (𝓡∂ (n + 1)) x).target] z) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_add_smul_nhdsGT z u, hline.mono fun t ht => ht.2⟩
    have h3 := h1.tendsto.comp h2
    rwa [hzq] at h3
  have hγs : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (𝓡∂ (n + 1)) x (chartInv x (z + t • u)) = z + t • u :=
    hline.mono fun t ht => (extChartAt (𝓡∂ (n + 1)) x).right_inv ht.2
  have hγb : ∀ᶠ t in 𝓝[>] (0 : ℝ), chartInv x (z + t • u) ∉ (𝓡∂ (n + 1)).boundary M := by
    filter_upwards [hline, hγs] with t ht h1 h2
    have h3 := (mem_boundary_iff ((extChartAt (𝓡∂ (n + 1)) x).map_target ht.2)).1 h2
    have h4 : (extChartAt (𝓡∂ (n + 1)) x (chartInv x (z + t • u))) 0 = 0 := h3
    rw [h1] at h4
    exact ht.1.ne' h4
  have hγΩ : Tendsto (fun t : ℝ => chartInv x (z + t • u)) (𝓝[>] 0)
      (𝓝[{y | y ∉ (𝓡∂ (n + 1)).boundary M ∧ y ∉ S}] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hγ, ?_⟩
    filter_upwards [hγb, hline, eventually_line_not_mem hq h hd hperp] with t h1 h2 h3
    exact ⟨h1, fun h4 => h3 ⟨h2.2, h4⟩⟩
  -- the same line in the second chart
  have hw := tendsto_transition hq hq' hin
  have hγ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), chartInv x (z + t • u) ∈ (extChartAt (𝓡∂ (n + 1)) x').source :=
    hγ.eventually ((isOpen_extChartAt_source x').mem_nhds hq')
  have hin' : Inside x' q d := by
    rcases inside_or_inside_neg hq' h hd hperp with h1 | h1 | h1
    · exact h1
    · exact Or.inl h1
    · by_cases h0 : 0 < z' 0
      · exact Or.inl h0
      have h2 : z' 0 = 0 := le_antisymm (not_lt.1 h0) (extChartAt_zero_nonneg hq')
      have hc0 : Continuous fun z : Euc (n + 1) => z 0 := by fun_prop
      have h3 : 0 ≤ (chartVec x' q d) 0 := by
        refine ge_of_tendsto (hc0.continuousAt.tendsto.comp hw) ?_
        filter_upwards [hγ', self_mem_nhdsWithin] with t h4 (h5 : 0 < t)
        have h6 := extChartAt_zero_nonneg h4
        change 0 ≤ t⁻¹ * ((extChartAt (𝓡∂ (n + 1)) x' (chartInv x (z + t • u))) 0 - z' 0)
        rw [h2, sub_zero]
        exact mul_nonneg (inv_nonneg.2 h5.le) h6
      rw [chartVec_neg] at h1
      have h4 : 0 < -(chartVec x' q d) 0 := h1
      linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), s (z + t • u) = δ :=
    (tendsto_id.prodMk (tendsto_const_nhds (x := u))).eventually hs
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      s' (z' + t • (t⁻¹ • (extChartAt (𝓡∂ (n + 1)) x' (chartInv x (z + t • u)) - z'))) = δ' :=
    (tendsto_id.prodMk hw).eventually (hs' hin')
  obtain ⟨t, h3, h4, h5, h6, h7⟩ := (h1.and (h2.and (hγs.and ((hγΩ.eventually hc).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ)))))).exists
  have h8 : (t : ℝ) ≠ 0 := (show 0 < t from h7).ne'
  rw [smul_smul, mul_inv_cancel₀ h8, one_smul, add_sub_cancel] at h4
  rw [h5, h3, h4] at h6
  exact h6

private theorem IsOriented.eq_smul_of_side [NeZero n] {S : Set M} {x x' : M} {s s' : Euc (n + 1) → ℤˣ} {V V' : Set M}
    {ν ν' : Field n M} (hν : IsOriented S x s V ν) (hν' : IsOriented S x' s' V' ν') {q : M} (hqS : q ∈ S) (hqV : q ∈ V)
    (hqV' : q ∈ V') (hside : q ∉ (𝓡∂ (n + 1)).boundary M ∨ q ∉ closure (S \ (𝓡∂ (n + 1)).boundary M)) {c : ℤˣ}
    (hc : ∀ᶠ y in 𝓝[{y | y ∉ (𝓡∂ (n + 1)).boundary M ∧ y ∉ S}] q,
      s (extChartAt (𝓡∂ (n + 1)) x y) = c * s' (extChartAt (𝓡∂ (n + 1)) x' y)) :
    ν q = ((c : ℤ) : ℝ) • ν' q := by
  have h : q ∈ regInterior n S := by
    rcases hν.reg ⟨hqS, hqV⟩ with h | h
    · exact h
    · have h1 := regBoundary_subset_closure (n := n) S h
      obtain ⟨F, B, W, -, h0, -, hF0, -, -, -, -, hbd⟩ := h.2.1
      have h2 : q ∈ (𝓡∂ (n + 1)).boundary M := by rw [← hF0]; exact hbd 0 h0 rfl
      exact (hside.elim (fun h3 => h3 h2) fun h3 => h3 h1).elim
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  have hsrc := hν.source hqV
  have hsrc' := hν'.source hqV'
  have hnorm := hν.norm_eq q ⟨hqS, hqV⟩
  have hperp := hν.normal q ⟨hqS, hqV⟩
  have hnorm' : ‖-ν q‖ = 1 := by rw [norm_neg, hnorm]
  have hperp' : ∀ w ∈ tangentPlane n S q, inner ℝ (-ν q) w = 0 := fun w hw => by
    rw [inner_neg_left, hperp w hw, neg_zero]
  have hs := hν.side q ⟨hqS, hqV⟩ hside
  have hs' := hν'.side q ⟨hqS, hqV'⟩ hside
  have h1 : finrank ℝ (TangentSpace (𝓡∂ (n + 1)) q) = n + 1 := finrank_tangentSpace q
  have h2 : finrank ℝ (tangentPlane n S q) = n := finrank_tangentPlane h
  -- it is enough to know that the factor has the right value
  have key : ∀ κ : ℤˣ, ν' q = ((κ : ℤ) : ℝ) • ν q → c = κ → ν q = ((c : ℤ) : ℝ) • ν' q := by
    rintro κ h3 rfl
    rw [h3, smul_smul]
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp
  rcases eq_or_eq_neg_of_normal (V := TangentSpace (𝓡∂ (n + 1)) q) (P := tangentPlane n S q) h1 h2 (ν := ν q) (μ := ν' q)
    hnorm (hν'.norm_eq q ⟨hqS, hqV'⟩) hperp (hν'.normal q ⟨hqS, hqV'⟩) with he | he
  · refine key 1 (by rw [he]; simp) ?_
    rw [he] at hs'
    rcases inside_or_inside_neg hsrc h hnorm hperp with hin | hin
    · have h3 := Points.eq_mul hsrc hsrc' h hnorm hperp hin (hs.1 hin) hs'.1 hc
      rw [mul_one] at h3
      exact h3.symm
    · have h3 := Points.eq_mul hsrc hsrc' h hnorm' hperp' hin (hs.2 hin) hs'.2 hc
      rw [mul_neg, mul_one] at h3
      exact (neg_injective h3).symm
  · refine key (-1) (by rw [he]; simp) ?_
    rw [he] at hs'
    rcases inside_or_inside_neg hsrc h hnorm hperp with hin | hin
    · have h3 := Points.eq_mul (δ' := -1) hsrc hsrc' h hnorm hperp hin (hs.1 hin) (by
        have h4 := hs'.2
        rwa [neg_neg] at h4) hc
      rw [mul_neg, mul_one] at h3
      rw [h3, neg_neg]
    · have h3 := Points.eq_mul hsrc hsrc' h hnorm' hperp' hin (hs.2 hin) hs'.1 hc
      rw [mul_one] at h3
      exact h3.symm

/-- **Unit normals to the positive sides of two signs.**  If the signs differ near `q` by the factor `c`, then so do the
normals at `q`. -/
theorem IsOriented.eq_smul [NeZero n] {S : Set M} {x x' : M} {s s' : Euc (n + 1) → ℤˣ} {V V' : Set M}
    {ν ν' : Field n M} (hν : IsOriented S x s V ν) (hν' : IsOriented S x' s' V' ν') {q : M} (hqS : q ∈ S) (hqV : q ∈ V)
    (hqV' : q ∈ V') {c : ℤˣ}
    (hc : ∀ᶠ y in 𝓝[{y | y ∉ (𝓡∂ (n + 1)).boundary M ∧ y ∉ S}] q,
      s (extChartAt (𝓡∂ (n + 1)) x y) = c * s' (extChartAt (𝓡∂ (n + 1)) x' y)) :
    ν q = ((c : ℤ) : ℝ) • ν' q := by
  by_cases hcl : q ∈ closure (S \ (𝓡∂ (n + 1)).boundary M)
  · haveI : (𝓝[S \ (𝓡∂ (n + 1)).boundary M] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hsrc := hν.source hqV
    have h1 : ContinuousWithinAt (fun y => chartVec x y (ν y)) (S \ (𝓡∂ (n + 1)).boundary M) q :=
      (continuousAt_chartVec (ν := ν) hsrc (hν.cont q ⟨hqS, hqV⟩)).continuousWithinAt
    have h2 : Tendsto (fun y => ((c : ℤ) : ℝ) • chartVec x y (ν' y)) (𝓝[S \ (𝓡∂ (n + 1)).boundary M] q)
        (𝓝 (((c : ℤ) : ℝ) • chartVec x q (ν' q))) :=
      Filter.Tendsto.const_smul
        (continuousAt_chartVec (ν := ν') hsrc (hν'.cont q ⟨hqS, hqV'⟩)).continuousWithinAt.tendsto _
    have h3 : (fun y => chartVec x y (ν y)) =ᶠ[𝓝[S \ (𝓡∂ (n + 1)).boundary M] q]
        fun y => ((c : ℤ) : ℝ) • chartVec x y (ν' y) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hν.isOpen.mem_nhds hqV),
        mem_nhdsWithin_of_mem_nhds (hν'.isOpen.mem_nhds hqV'),
        mem_nhdsWithin_of_mem_nhds (eventually_nhds_nhdsWithin.2 hc)] with y h4 h5 h6 h7
      rw [hν.eq_smul_of_side hν' h4.1 h5 h6 (Or.inl h4.2) h7, chartVec_smul]
    apply (chartVec_bijective hsrc).1
    rw [chartVec_smul]
    exact tendsto_nhds_unique_of_eventuallyEq h1.tendsto h2 h3
  · exact hν.eq_smul_of_side hν' hqS hqV hqV' (Or.inr hcl) hc

end FreeBoundaryYau
