-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.SideOfSheet
public import FreeBoundaryYau.BoundarySheet

/-!
# A sheet with boundary extended across its edge

In the chart the extension is `2 f (y', 0) - f (y', -y₀)` for `y₀ < 0`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

/-- A function on the union of two sets that has the derivative `G'` within both, with `G'` continuous within both, is `C¹`. -/
theorem contDiffAt_of_two_sides {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {G' : E → E →L[ℝ] F} {H K U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U) (hHK : U ⊆ H ∪ K)
    (hH : ∀ y ∈ U, HasFDerivWithinAt G (G' y) H y ∧ ContinuousWithinAt G' H y)
    (hK : ∀ y ∈ U, HasFDerivWithinAt G (G' y) K y ∧ ContinuousWithinAt G' K y) : ContDiffAt ℝ 1 G x := by
  refine contDiffAt_one_iff.2 ⟨G', U, hU.mem_nhds hx, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((hH y hy).2.union (hK y hy).2).mono hHK
  · exact ((hH y hy).1.union (hK y hy).1).hasFDerivAt (mem_of_superset (hU.mem_nhds hy) hHK)

/-- A `C¹` function on a half ball has a `C¹` extension to a neighborhood of `0`, by `2 f (y', 0) - f (y', -y₀)` for `y₀ < 0`. -/
theorem exists_reflection_extension {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Euc n → E}
    {ρ : ℝ} (hρ : 0 < ρ) (hf : ContDiffOn ℝ 1 f (ball 0 ρ ∩ {y | 0 ≤ y 0})) :
    ∃ G : Euc n → E, ContDiffAt ℝ 1 G 0 ∧ (∀ y, 0 ≤ y 0 → G y = f y) ∧
      ∀ y, y 0 < 0 → G y = (2 : ℝ) • f (y - y 0 • EuclideanSpace.single 0 1) - f (y - (2 * y 0) • EuclideanSpace.single 0 1) := by
  classical
  set e : Euc n := EuclideanSpace.single 0 1 with he
  have he0 : e 0 = 1 := by simp [he]
  let P : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).smulRight e
  let R : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n) - (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).smulRight e
  have hP : ∀ y, P y = y - y 0 • e := fun y => rfl
  have hR : ∀ y, R y = y - (2 * y 0) • e := fun y => by
    change y - (2 : ℝ) • (y 0 • e) = _
    rw [smul_smul]
  have hP0 : ∀ y, (P y) 0 = 0 := fun y => by
    rw [hP]; change y 0 - y 0 * e 0 = 0; rw [he0]; ring
  have hR0 : ∀ y, (R y) 0 = - y 0 := fun y => by
    rw [hR]; change y 0 - 2 * y 0 * e 0 = _; rw [he0]; ring
  have hoff : ∀ i, i ≠ 0 → e i = 0 := fun i hi => by simp [he, hi]
  have hPn : ∀ y, ‖P y‖ ≤ ‖y‖ := fun y => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hP0, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · have h1 : (P y) i = y i := by
        rw [hP]; change y i - y 0 * e i = y i; rw [hoff i hi]; ring
      rw [h1]
  have hRn : ∀ y, ‖R y‖ = ‖y‖ := fun y => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hR0, norm_neg]
    · have h1 : (R y) i = y i := by
        rw [hR]; change y i - 2 * y 0 * e i = y i; rw [hoff i hi]; ring
      rw [h1]
  set H : Set (Euc n) := ball 0 ρ ∩ {y | 0 ≤ y 0} with hH
  let K : Set (Euc n) := ball 0 ρ ∩ {y | y 0 ≤ 0}
  have hc0 : Continuous fun y : Euc n => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous
  have hPK : MapsTo P K H := fun y hy =>
    ⟨mem_ball_zero_iff.2 ((hPn y).trans_lt (mem_ball_zero_iff.1 hy.1)), (hP0 y).ge⟩
  have hRK : MapsTo R K H := fun y hy =>
    ⟨mem_ball_zero_iff.2 (by rw [hRn]; exact mem_ball_zero_iff.1 hy.1), by
      change 0 ≤ (R y) 0
      rw [hR0]
      have h1 : y 0 ≤ 0 := hy.2
      linarith⟩
  have hHclosed : closure H ⊆ {y | 0 ≤ y 0} :=
    closure_minimal inter_subset_right (isClosed_le continuous_const hc0)
  have hKclosed : closure K ⊆ {y | y 0 ≤ 0} :=
    closure_minimal inter_subset_right (isClosed_le hc0 continuous_const)
  have hud : UniqueDiffOn ℝ H := by
    refine uniqueDiffOn_convex ((convex_ball _ _).inter ?_) ⟨(ρ / 2) • e, mem_interior_iff_mem_nhds.2 (inter_mem
      (isOpen_ball.mem_nhds ?_) (mem_of_superset ((isOpen_lt continuous_const hc0).mem_nhds ?_) fun z (hz : 0 < z 0) => hz.le))⟩
    · exact (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap
    · have h1 : ‖e‖ = 1 := by simp [he]
      rw [mem_ball_zero_iff, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change 0 < ρ / 2 * e 0
      rw [he0]; positivity
  let f' : Euc n → Euc n →L[ℝ] E := fderivWithin ℝ f H
  have hf' : ContinuousOn f' H := hf.continuousOn_fderivWithin hud le_rfl
  have hfd : ∀ y ∈ H, HasFDerivWithinAt f (f' y) H y := fun y hy => (hf.differentiableOn (by simp) y hy).hasFDerivWithinAt
  -- the extension and its derivative on the other side
  let g₂ : Euc n → E := fun y => (2 : ℝ) • f (P y) - f (R y)
  let g₂' : Euc n → Euc n →L[ℝ] E := fun y => (2 : ℝ) • (f' (P y)).comp P - (f' (R y)).comp R
  let G : Euc n → E := fun y => if 0 ≤ y 0 then f y else g₂ y
  let G' : Euc n → Euc n →L[ℝ] E := fun y => if 0 ≤ y 0 then f' y else g₂' y
  have hedge : ∀ y : Euc n, y 0 = 0 → P y = y ∧ R y = y := fun y hy => by
    rw [hP, hR, hy]; simp
  have hGK : ∀ y ∈ K, G y = g₂ y := fun y hy => by
    by_cases h0 : 0 ≤ y 0
    · obtain ⟨h1, h2⟩ := hedge y (le_antisymm hy.2 h0)
      simp only [G, if_pos h0, g₂, h1, h2]
      rw [two_smul, add_sub_cancel_right]
    · exact if_neg h0
  have hGK' : ∀ y ∈ K, G' y = g₂' y := fun y hy => by
    by_cases h0 : 0 ≤ y 0
    · obtain ⟨h1, h2⟩ := hedge y (le_antisymm hy.2 h0)
      simp only [G', if_pos h0, g₂', h1, h2]
      ext w
      change f' y w = (2 : ℝ) • f' y (P w) - f' y (R w)
      rw [← map_smul, ← map_sub]
      congr 1
      rw [hP, hR, smul_sub, smul_smul, two_smul]
      abel
    · exact if_neg h0
  have hg₂ : ∀ y ∈ K, HasFDerivWithinAt g₂ (g₂' y) K y := fun y hy =>
    (((hfd _ (hPK hy)).comp y P.hasFDerivWithinAt hPK).const_smul (2 : ℝ)).sub ((hfd _ (hRK hy)).comp y R.hasFDerivWithinAt hRK)
  have hg₂' : ContinuousOn g₂' K :=
    (((hf'.comp P.continuous.continuousOn hPK).clm_comp continuousOn_const).const_smul (2 : ℝ)).sub
      ((hf'.comp R.continuous.continuousOn hRK).clm_comp continuousOn_const)
  refine ⟨G, contDiffAt_of_two_sides (G' := G') (H := H) (K := K) isOpen_ball (mem_ball_self hρ) (fun y hy => ?_) (fun y hy => ?_)
    (fun y hy => ?_), fun y hy => if_pos hy, fun y hy => ?_⟩
  · exact (le_total 0 (y 0)).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩
  · by_cases h0 : 0 ≤ y 0
    · have hyH : y ∈ H := ⟨hy, h0⟩
      have h1 : G' y = f' y := if_pos h0
      refine ⟨?_, ?_⟩
      · rw [h1]
        exact (hfd y hyH).congr (fun z hz => if_pos hz.2) (if_pos h0)
      · exact (hf' y hyH).congr (fun z hz => if_pos hz.2) h1
    · have h1 : y ∉ closure H := fun h => h0 (hHclosed h)
      exact ⟨HasFDerivWithinAt.of_notMem_closure h1, continuousWithinAt_of_notMem_closure h1⟩
  · by_cases h0 : y 0 ≤ 0
    · have hyK : y ∈ K := ⟨hy, h0⟩
      refine ⟨?_, ?_⟩
      · rw [hGK' y hyK]
        exact (hg₂ y hyK).congr hGK (hGK y hyK)
      · exact (hg₂' y hyK).congr hGK' (hGK' y hyK)
    · have h1 : y ∉ closure K := fun h => h0 (hKclosed h)
      exact ⟨HasFDerivWithinAt.of_notMem_closure h1, continuousWithinAt_of_notMem_closure h1⟩
  · have h1 : G y = g₂ y := if_neg (not_le.2 hy)
    rw [h1]
    simp only [g₂, hP, hR]

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- Near a point of the regular boundary the hypersurface is in the chart the part `0 ≤ y₀` of an immersed `C¹` disk, and the rest of the
disk lies outside the half space. -/
theorem exists_extended_sheet [NeZero n] {S : Set M} {x : M} (hx : x ∈ regBoundary n S) :
    ∃ G : Euc n → Euc (n + 1), G 0 = extChartAt (𝓡∂ (n + 1)) x x ∧ ContDiffAt ℝ 1 G 0 ∧
      Function.Injective (fderiv ℝ G 0) ∧ 0 < (fderiv ℝ G 0 (EuclideanSpace.single 0 1)) 0 ∧
      (∀ᶠ y in 𝓝 (0 : Euc n), 0 ≤ y 0 → G y ∈ chartSet x S) ∧ (∀ᶠ y in 𝓝 (0 : Euc n), y 0 < 0 → (G y) 0 < 0) ∧
      ∀ V ∈ 𝓝 (0 : Euc n), ∀ᶠ z in 𝓝 (G 0), z ∈ chartSet x S → ∃ y ∈ V, 0 ≤ y 0 ∧ G y = z := by
  obtain ⟨hS, ⟨F, B, W, hB, h0B, hW, hF0, hF, hF', hFe, hFS, hbd⟩, W', ν, hW', hqW', -, -, hort⟩ := id hx
  obtain ⟨v, hv, hv'⟩ := hort x ⟨hS, hqW'⟩ hx.2.1
  subst hF0
  obtain ⟨ρ, hρ, D, hD, hball, hgs, hgD, hedge, hDe⟩ :=
    exists_halfBall_chart hB h0B hW hF hF' hFe hFS hbd ⟨v, hv, hv'.2.1⟩
  obtain ⟨r, hr, hrad⟩ := exists_radius_boundarySheet hB h0B hW hF hF' hFe hFS hbd ⟨v, hv, hv'.2.1⟩
  set φ := extChartAt (𝓡∂ (n + 1)) (F 0) with hφ
  set g : Euc n → Euc (n + 1) := fun y => φ (F ((𝓡∂ n).symm y)) with hg
  obtain ⟨G, hG, hG1, hG2⟩ := exists_reflection_extension hρ hgs
  have hrange : range (𝓡∂ n) = {y : Euc n | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace n
  have hval : ∀ y : Euc n, 0 ≤ y 0 → ((𝓡∂ n).symm y).1 = y := fun y hy => (𝓡∂ n).right_inv (by rw [hrange]; exact hy)
  have hsymm : ∀ y : EuclideanHalfSpace n, (𝓡∂ n).symm y.1 = y := fun y => (𝓡∂ n).left_inv y
  have hsymm0 : (𝓡∂ n).symm (0 : Euc n) = 0 := by
    have h1 := (𝓡∂ n).left_inv (0 : EuclideanHalfSpace n)
    rwa [modelWithCornersEuclideanHalfSpace_zero] at h1
  have hG0 : G 0 = φ (F 0) := by rw [hG1 0 (by simp), hg]; simp only [hsymm0]
  have hGD : fderiv ℝ G 0 = D := by
    have h1 : HasFDerivWithinAt g (fderiv ℝ G 0) {y : Euc n | 0 ≤ y 0} 0 :=
      ((hG.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt).congr (fun y hy => (hG1 y hy).symm)
        (hG1 0 (by simp)).symm
    have h2 := (𝓡∂ n).uniqueDiffOn 0 (by rw [hrange]; simp)
    rw [hrange] at h2
    exact h2.eq h1 hgD
  have hmem : ∀ y ∈ B, F y ∈ S ∩ W := fun y hy => by rw [← hFS]; exact ⟨y, hy, rfl⟩
  refine ⟨G, hG0, hG, by rw [hGD]; exact hD, by rw [hGD]; exact hDe, ?_, ?_, fun V hV => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with y hy hy0
    rw [hG1 y hy0]
    obtain ⟨h1, h2⟩ := hball y hy
    refine ⟨φ.map_source h2, ?_⟩
    have h3 : chartInv (F 0) (g y) = F ((𝓡∂ n).symm y) := φ.left_inv h2
    rw [h3]
    exact (hmem _ h1).1
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (lt_min hρ hr))] with y hy hy0
    set e : Euc n := EuclideanSpace.single 0 1 with he
    have he0 : e 0 = 1 := by simp [he]
    have hoff : ∀ i, i ≠ 0 → e i = 0 := fun i hi => by simp [he, hi]
    have hyn := mem_ball_zero_iff.1 hy
    have h1 : (y - y 0 • e) 0 = 0 := by change y 0 - y 0 * e 0 = 0; rw [he0]; ring
    have h2 : (y - (2 * y 0) • e) 0 = -y 0 := by change y 0 - 2 * y 0 * e 0 = _; rw [he0]; ring
    have h3 : ‖y - y 0 • e‖ ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      rcases eq_or_ne i 0 with rfl | hi
      · rw [h1, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · have h4 : (y - y 0 • e) i = y i := by change y i - y 0 * e i = y i; rw [hoff i hi]; ring
        rw [h4]
    have h4 : ‖y - (2 * y 0) • e‖ = ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_ne i 0 with rfl | hi
      · rw [h2, norm_neg]
      · have h5 : (y - (2 * y 0) • e) i = y i := by change y i - 2 * y 0 * e i = y i; rw [hoff i hi]; ring
        rw [h5]
    have h5 : (g (y - y 0 • e)) 0 = 0 :=
      hedge _ (mem_ball_zero_iff.2 (h3.trans_lt (hyn.trans_le (min_le_left _ _)))) h1
    have h6 : 0 < (g (y - (2 * y 0) • e)) 0 := by
      have h7 := hball (y - (2 * y 0) • e) (mem_ball_zero_iff.2 (by rw [h4]; exact hyn.trans_le (min_le_left _ _)))
      have h8 : ((𝓡∂ n).symm (y - (2 * y 0) • e)).1 = y - (2 * y 0) • e := hval _ (by rw [h2]; linarith)
      have h9 := (hrad ((𝓡∂ n).symm (y - (2 * y 0) • e)) (by rw [h8, h4]; exact hyn.trans_le (min_le_right _ _))).2
        (by rw [h8, h2]; linarith)
      exact lt_of_le_of_ne (boundaryCoord_nonneg (n := n) (F 0) h7.2) fun h => h9 ((mem_boundary_iff h7.2).2 h.symm)
    rw [hG2 y hy0]
    change 2 * (g (y - y 0 • e)) 0 - (g (y - (2 * y 0) • e)) 0 < 0
    rw [h5]
    linarith
  · have hVB : (Subtype.val : B → EuclideanHalfSpace n) ⁻¹' ((fun y : EuclideanHalfSpace n => y.1) ⁻¹' V) ∈ 𝓝 (⟨0, h0B⟩ : B) := by
      refine continuous_subtype_val.continuousAt.preimage_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds ?_)
      exact hV
    rw [hFe.isInducing.nhds_eq_comap] at hVB
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hVB
    change U ∈ 𝓝 (F 0) at hU
    have h1 : ContinuousWithinAt φ.symm φ.target (φ (F 0)) :=
      continuousOn_extChartAt_symm (F 0) _ (φ.map_source (mem_extChartAt_source (F 0)))
    have h2 : φ.symm (φ (F 0)) = F 0 := φ.left_inv (mem_extChartAt_source (F 0))
    have h3 : ∀ᶠ z in 𝓝[φ.target] (φ (F 0)), φ.symm z ∈ W ∩ U := by
      refine h1.eventually ?_
      rw [h2]
      exact inter_mem (hW.mem_nhds (hmem 0 h0B).2) hU
    rw [hG0]
    filter_upwards [eventually_nhdsWithin_iff.1 h3] with z hz hzS
    have hz' := hz hzS.1
    have h4 : φ.symm z ∈ F '' B := by rw [hFS]; exact ⟨hzS.2, hz'.1⟩
    obtain ⟨y, hy, hyz⟩ := h4
    refine ⟨y.1, @hUV ⟨y, hy⟩ (by rw [mem_preimage]; change F y ∈ U; rw [hyz]; exact hz'.2), y.2, ?_⟩
    rw [hG1 _ y.2, hg]
    simp only [hsymm, hyz]
    exact φ.right_inv hzS.1

end FreeBoundaryYau
