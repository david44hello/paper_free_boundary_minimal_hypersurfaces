-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Contact
public import FreeBoundaryYau.TangentPlane
public import FreeBoundaryYau.Regular

/-!
# A sheet that meets the boundary transversally

Near a boundary point of such a sheet only the points of its edge lie on the boundary of the manifold.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] in
/-- A function on a half ball that vanishes on the edge and has a positive derivative in the inward direction at `0` is positive
off the edge near `0`. -/
theorem exists_radius_pos [NeZero n] {g : Euc n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ 1 g (ball 0 ρ ∩ {y | 0 ≤ y 0})) (h0 : ∀ y ∈ ball (0 : Euc n) ρ, y 0 = 0 → g y = 0)
    (hd : 0 < fderivWithin ℝ g (ball 0 ρ ∩ {y | 0 ≤ y 0}) 0 (EuclideanSpace.single 0 1)) :
    ∃ r > 0, r ≤ ρ ∧ ∀ y : Euc n, ‖y‖ < r → 0 < y 0 → 0 < g y := by
  set H : Set (Euc n) := ball 0 ρ ∩ {y | 0 ≤ y 0} with hH
  set e : Euc n := EuclideanSpace.single 0 1 with he
  have he0 : e 0 = 1 := by simp [he]
  have hintH : ∀ y ∈ ball (0 : Euc n) ρ, 0 < y 0 → H ∈ 𝓝 y := fun y hy hy0 =>
    inter_mem (isOpen_ball.mem_nhds hy)
      (mem_of_superset ((isOpen_lt continuous_const (by fun_prop : Continuous fun y : Euc n => y 0)).mem_nhds hy0)
        fun z (hz : 0 < z 0) => hz.le)
  have hconv : Convex ℝ H := by
    refine (convex_ball _ _).inter ?_
    exact (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap
  have hne : (interior H).Nonempty := by
    refine ⟨(ρ / 2) • e, mem_interior_iff_mem_nhds.2 (hintH _ ?_ ?_)⟩
    · have h1 : ‖e‖ = 1 := by simp [he]
      rw [mem_ball_zero_iff, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change 0 < ρ / 2 * e 0
      rw [he0]
      positivity
  have hud : UniqueDiffOn ℝ H := uniqueDiffOn_convex hconv hne
  have h0H : (0 : Euc n) ∈ H := ⟨mem_ball_self hρ, by simp⟩
  have hcont : ContinuousWithinAt (fun y => fderivWithin ℝ g H y e) H 0 :=
    ((hg.continuousOn_fderivWithin hud le_rfl) 0 h0H).clm_apply continuousWithinAt_const
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcont.eventually (lt_mem_nhds hd))
  refine ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun y hy hy0 => ?_⟩
  -- the segment from the edge to `y`
  let γ : ℝ → Euc n := fun t => y - y 0 • e + t • e
  have hγ0 : ∀ t, (γ t) 0 = t := fun t => by
    change y 0 - y 0 * e 0 + t * e 0 = t
    rw [he0]; ring
  have hγn : ∀ t ∈ Icc (0 : ℝ) (y 0), ‖γ t‖ ≤ ‖y‖ := by
    intro t ht
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hγ0, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hy0.le]
      exact pow_le_pow_left₀ ht.1 ht.2 2
    · have h1 : (γ t) i = y i := by
        change y i - y 0 * e i + t * e i = y i
        rw [he]
        simp [hi]
      rw [h1]
  have hγb : ∀ t ∈ Icc (0 : ℝ) (y 0), γ t ∈ ball (0 : Euc n) r ∧ γ t ∈ H := fun t ht => by
    have h1 := (hγn t ht).trans_lt hy
    refine ⟨mem_ball_zero_iff.2 (h1.trans_le (min_le_left _ _)), mem_ball_zero_iff.2 (h1.trans_le (min_le_right _ _)), ?_⟩
    change 0 ≤ (γ t) 0
    rw [hγ0]; exact ht.1
  have hγc : Continuous γ := by fun_prop
  have hmono : StrictMonoOn (fun t => g (γ t)) (Icc 0 (y 0)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hg.continuousOn.comp hγc.continuousOn fun t ht => (hγb t ht).2) fun t ht => ?_
    rw [interior_Icc] at ht
    have h1 := hγb t ⟨ht.1.le, ht.2.le⟩
    have h2 : H ∈ 𝓝 (γ t) := hintH _ h1.2.1 (by rw [hγ0]; exact ht.1)
    have h3 : HasFDerivAt g (fderivWithin ℝ g H (γ t)) (γ t) :=
      ((hg.differentiableOn (by simp) _ h1.2).hasFDerivWithinAt).hasFDerivAt h2
    have h4 : HasDerivAt (fun t : ℝ => t • e) e t := by simpa using (hasDerivAt_id t).smul_const e
    have h5 : HasDerivAt (fun t => g (γ t)) (fderivWithin ℝ g H (γ t) e) t :=
      h3.comp_hasDerivAt t (h4.const_add (y - y 0 • e))
    rw [h5.deriv]
    exact hrsub h1
  have h1 := hmono (left_mem_Icc.2 hy0.le) (right_mem_Icc.2 hy0.le) hy0
  have h2 : γ (y 0) = y := by simp [γ]
  have h3 : g (γ 0) = 0 := h0 _ (hγb 0 (left_mem_Icc.2 hy0.le)).2.1 (hγ0 0)
  simp only [h2, h3] at h1
  exact h1

/-- The parametrization of a sheet with boundary in the chart at its boundary point `F 0`, on a half ball, if the tangent plane contains
a vector that points into the manifold: its derivative `D` maps the inward direction to an inward direction. -/
theorem exists_halfBall_chart [NeZero n] {S W : Set M} {F : EuclideanHalfSpace n → M}
    {B : Set (EuclideanHalfSpace n)} (hB : IsOpen B) (h0B : 0 ∈ B) (hW : IsOpen W)
    (hF : ContMDiffOn (𝓡∂ n) (𝓡∂ (n + 1)) ∞ F B)
    (hF' : ∀ y ∈ B, Function.Injective (mfderiv (𝓡∂ n) (𝓡∂ (n + 1)) F y))
    (hFe : IsEmbedding (B.domRestrict F)) (hFS : F '' B = S ∩ W)
    (hbd : ∀ y ∈ B, y.1 0 = 0 → F y ∈ (𝓡∂ (n + 1)).boundary M)
    (hort : ∃ v ∈ tangentPlane n S (F 0), 0 < normalCoord v) :
    ∃ ρ > 0, ∃ D : Euc n →L[ℝ] Euc (n + 1), Function.Injective D ∧
      (∀ y ∈ ball (0 : Euc n) ρ, (𝓡∂ n).symm y ∈ B ∧ F ((𝓡∂ n).symm y) ∈ (extChartAt (𝓡∂ (n + 1)) (F 0)).source) ∧
      ContDiffOn ℝ 1 (fun y => extChartAt (𝓡∂ (n + 1)) (F 0) (F ((𝓡∂ n).symm y))) (ball 0 ρ ∩ {y | 0 ≤ y 0}) ∧
      HasFDerivWithinAt (fun y => extChartAt (𝓡∂ (n + 1)) (F 0) (F ((𝓡∂ n).symm y))) D {y : Euc n | 0 ≤ y 0} 0 ∧
      (∀ y ∈ ball (0 : Euc n) ρ, y 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (F 0) (F ((𝓡∂ n).symm y))) 0 = 0) ∧
      0 < (D (EuclideanSpace.single 0 1)) 0 := by
  classical
  set φ := extChartAt (𝓡∂ (n + 1)) (F 0) with hφ
  let g : Euc n → Euc (n + 1) := fun y => φ (F ((𝓡∂ n).symm y))
  let D : Euc n →L[ℝ] Euc (n + 1) := mfderiv (𝓡∂ n) (𝓡∂ (n + 1)) F 0
  have hD : Function.Injective D := hF' 0 h0B
  have hrange : range (𝓡∂ n) = {y : Euc n | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace n
  have hsymm : ∀ y : EuclideanHalfSpace n, (𝓡∂ n).symm y.1 = y := fun y => (𝓡∂ n).left_inv y
  have hsymm0 : (𝓡∂ n).symm (0 : Euc n) = 0 := by
    have h1 := (𝓡∂ n).left_inv (0 : EuclideanHalfSpace n)
    rwa [modelWithCornersEuclideanHalfSpace_zero] at h1
  have hval : ∀ y : Euc n, 0 ≤ y 0 → ((𝓡∂ n).symm y).1 = y := fun y hy => (𝓡∂ n).right_inv (by rw [hrange]; exact hy)
  have hg0 : g 0 = φ (F 0) := by simp only [g, hsymm0]
  have hFa : ContMDiffAt (𝓡∂ n) (𝓡∂ (n + 1)) ∞ F 0 := hF.contMDiffAt (hB.mem_nhds h0B)
  have hsrcO : IsOpen φ.source := isOpen_extChartAt_source (F 0)
  -- the parameters where all is defined
  have hO : B ∩ F ⁻¹' φ.source ∈ 𝓝 (0 : EuclideanHalfSpace n) :=
    inter_mem (hB.mem_nhds h0B) (hFa.continuousAt.preimage_mem_nhds (hsrcO.mem_nhds (mem_extChartAt_source (F 0))))
  have hO' : (𝓡∂ n).symm ⁻¹' (B ∩ F ⁻¹' φ.source) ∈ 𝓝 (0 : Euc n) :=
    (𝓡∂ n).continuous_symm.continuousAt.preimage_mem_nhds (by rw [hsymm0]; exact hO)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hO'
  have hgs : ContDiffOn ℝ 1 g (ball 0 ρ ∩ {y | 0 ≤ y 0}) := by
    have h1 : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, Euc (n + 1)) ∞ (fun y => φ (F y)) (B ∩ F ⁻¹' φ.source) := by
      refine (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := F 0)).comp (hF.mono inter_subset_left) fun y hy => ?_
      have h2 := hy.2
      rwa [mem_preimage, hφ, extChartAt_source] at h2
    have h2 : ContMDiffOn 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc (n + 1)) ∞ g (ball 0 ρ ∩ {y | 0 ≤ y 0}) :=
      h1.comp ((𝓡∂ n).contMDiffOn_symm.mono (by rw [hrange]; exact inter_subset_right)) fun y hy => hball hy.1
    exact (contMDiffOn_iff_contDiffOn.1 h2).of_le (by simp)
  have hgD : HasFDerivWithinAt g D {y : Euc n | 0 ≤ y 0} 0 := by
    have h1 : HasFDerivWithinAt g D (range (𝓡∂ n)) ((𝓡∂ n) (0 : EuclideanHalfSpace n)) :=
      (hFa.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rwa [hrange, modelWithCornersEuclideanHalfSpace_zero] at h1
  -- the coordinate transverse to the boundary
  have hcoord : HasFDerivWithinAt (fun y => (g y) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp D)
      {y : Euc n | 0 ≤ y 0} 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp_hasFDerivWithinAt 0 hgD
  have hedge : ∀ y ∈ ball (0 : Euc n) ρ, y 0 = 0 → (g y) 0 = 0 := by
    intro y hy hy0
    have h1 := hball hy
    exact (mem_boundary_iff h1.2).1 (hbd _ h1.1 (by rw [hval y hy0.ge]; exact hy0))
  have hnn : ∀ y ∈ ball (0 : Euc n) ρ, 0 ≤ (g y) 0 := by
    intro y hy
    have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (F 0) (φ.map_source (hball hy).2)
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  -- one-sided slopes at `0`
  have hslope : ∀ w : Euc n, 0 ≤ w 0 → Tendsto (fun t : ℝ => t⁻¹ • ((g (t • w)) 0 - (g 0) 0)) (𝓝[>] 0) (𝓝 ((D w) 0)) := by
    intro w hw
    have hlim : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => t • w := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h1 := hcoord.lim (l := 𝓝[>] (0 : ℝ)) (c := fun t : ℝ => t⁻¹) (d := fun t : ℝ => t • w) (v := w) hlim (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add]
      exact mul_nonneg ht.le hw) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul])
    simp only [zero_add] at h1
    exact h1
  have hsmall : ∀ w : Euc n, ∀ᶠ t in 𝓝[>] (0 : ℝ), t • w ∈ ball (0 : Euc n) ρ := by
    intro w
    have h1 : Continuous fun t : ℝ => t • w := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_smul] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hg00 : (g 0) 0 = 0 := hedge 0 (mem_ball_self hρ) (by simp)
  have hDedge : ∀ w : Euc n, w 0 = 0 → (D w) 0 = 0 := by
    intro w hw
    refine tendsto_nhds_unique (hslope w hw.ge) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hsmall w] with t ht
    rw [hedge _ ht (by change t * w 0 = 0; rw [hw, mul_zero]), hg00, sub_zero, smul_zero]
  have hDe : 0 ≤ (D (EuclideanSpace.single 0 1)) 0 := by
    refine ge_of_tendsto (hslope (EuclideanSpace.single 0 1) (by simp)) ?_
    filter_upwards [hsmall (EuclideanSpace.single 0 1), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [hg00, sub_zero]
    exact mul_nonneg (inv_nonneg.2 ht0.le) (hnn _ ht)
  -- the tangent plane lies in the range of the derivative
  let T : Set (Euc (n + 1)) := φ '' (S ∩ φ.source)
  have hcone : tangentConeAt ℝ T (φ (F 0)) ⊆ LinearMap.range D.toLinearMap := by
    let G : Euc n → Euc (n + 1) := fun y => if 0 ≤ y 0 then g y else g 0 + D y
    have hG0 : G 0 = φ (F 0) := by simp only [G]; rw [if_pos (by simp), hg0]
    have hGd : HasFDerivAt G D 0 := by
      have h1 : HasFDerivWithinAt G D {y : Euc n | 0 ≤ y 0} 0 :=
        hgD.congr (fun y hy => if_pos hy) (if_pos (by simp))
      have h2 : HasFDerivWithinAt G D {y : Euc n | 0 ≤ y 0}ᶜ 0 := by
        have h3 : HasFDerivWithinAt (fun y => g 0 + D y) D {y : Euc n | 0 ≤ y 0}ᶜ 0 :=
          (D.hasFDerivAt.const_add (g 0)).hasFDerivWithinAt
        refine h3.congr (fun y hy => if_neg hy) ?_
        simp only [G]
        rw [if_pos (by simp), map_zero, add_zero]
      have h3 := h1.union h2
      rwa [union_compl_self, hasFDerivWithinAt_univ] at h3
    rw [← hG0]
    refine tangentConeAt_subset_range hGd hD fun V hV => ?_
    rw [hG0]
    have hVB : (Subtype.val : B → EuclideanHalfSpace n) ⁻¹' (Subtype.val ⁻¹' V) ∈ 𝓝 (⟨0, h0B⟩ : B) := by
      refine continuous_subtype_val.continuousAt.preimage_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds ?_)
      exact hV
    rw [hFe.isInducing.nhds_eq_comap] at hVB
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hVB
    change U ∈ 𝓝 (F 0) at hU
    have hF0W : F 0 ∈ S ∩ W := by rw [← hFS]; exact ⟨0, h0B, rfl⟩
    have h1 : ContinuousWithinAt φ.symm φ.target (φ (F 0)) :=
      continuousOn_extChartAt_symm (F 0) _ (φ.map_source (mem_extChartAt_source (F 0)))
    have h2 : φ.symm (φ (F 0)) = F 0 := φ.left_inv (mem_extChartAt_source (F 0))
    have h3 : ∀ᶠ z in 𝓝[φ.target] (φ (F 0)), φ.symm z ∈ W ∩ U := by
      refine h1.eventually ?_
      rw [h2]
      exact inter_mem (hW.mem_nhds hF0W.2) hU
    have hTt : T ⊆ φ.target := by
      rintro _ ⟨s, hs, rfl⟩
      exact φ.map_source hs.2
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ hTt h3] with z hz hz'
    obtain ⟨s, hs, rfl⟩ := hz
    rw [φ.left_inv hs.2] at hz'
    have h4 : s ∈ F '' B := by rw [hFS]; exact ⟨hs.1, hz'.1⟩
    obtain ⟨y, hy, rfl⟩ := h4
    refine ⟨y.1, @hUV ⟨y, hy⟩ hz'.2, ?_⟩
    simp only [G]
    rw [if_pos y.2]
    simp only [g, hsymm]
  obtain ⟨v, hv, hv0⟩ := hort
  have hvD : v ∈ LinearMap.range D.toLinearMap := (Submodule.span_le.2 hcone) hv
  obtain ⟨w, rfl⟩ := hvD
  have hDe' : 0 < (D (EuclideanSpace.single 0 1)) 0 := by
    refine hDe.lt_of_ne fun h1 => ?_
    have h2 : w = (w - w 0 • EuclideanSpace.single 0 1) + w 0 • EuclideanSpace.single 0 1 := by abel
    have h3 : (D w) 0 = 0 := by
      rw [h2, map_add, map_smul]
      change (D (w - w 0 • EuclideanSpace.single 0 1)) 0 + w 0 * (D (EuclideanSpace.single 0 1)) 0 = 0
      rw [← h1, mul_zero, add_zero]
      exact hDedge _ (by simp)
    exact (show 0 < (D w) 0 from hv0).ne' h3
  exact ⟨ρ, hρ, D, hD, fun y hy => hball hy, hgs, hgD, hedge, hDe'⟩

/-- Near a boundary point of a sheet whose tangent plane contains a vector that points into the manifold, the
points off the edge of the sheet are interior points of the manifold. -/
theorem exists_radius_boundarySheet [NeZero n] {S W : Set M} {F : EuclideanHalfSpace n → M}
    {B : Set (EuclideanHalfSpace n)} (hB : IsOpen B) (h0B : 0 ∈ B) (hW : IsOpen W)
    (hF : ContMDiffOn (𝓡∂ n) (𝓡∂ (n + 1)) ∞ F B)
    (hF' : ∀ y ∈ B, Function.Injective (mfderiv (𝓡∂ n) (𝓡∂ (n + 1)) F y))
    (hFe : IsEmbedding (B.domRestrict F)) (hFS : F '' B = S ∩ W)
    (hbd : ∀ y ∈ B, y.1 0 = 0 → F y ∈ (𝓡∂ (n + 1)).boundary M)
    (hort : ∃ v ∈ tangentPlane n S (F 0), 0 < normalCoord v) :
    ∃ r > 0, ∀ y : EuclideanHalfSpace n, ‖y.1‖ < r → y ∈ B ∧ (0 < y.1 0 → F y ∉ (𝓡∂ (n + 1)).boundary M) := by
  obtain ⟨ρ, hρ, D, -, hball, hgs, hgD, hedge, hDe'⟩ := exists_halfBall_chart hB h0B hW hF hF' hFe hFS hbd hort
  let g : Euc n → Euc (n + 1) := fun y => extChartAt (𝓡∂ (n + 1)) (F 0) (F ((𝓡∂ n).symm y))
  have hrange : range (𝓡∂ n) = {y : Euc n | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace n
  have hsymm : ∀ y : EuclideanHalfSpace n, (𝓡∂ n).symm y.1 = y := fun y => (𝓡∂ n).left_inv y
  have hcoord : HasFDerivWithinAt (fun y => (g y) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp D)
      {y : Euc n | 0 ≤ y 0} 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp_hasFDerivWithinAt 0 hgD
  -- the radius
  have hgs0 : ContDiffOn ℝ 1 (fun y => (g y) 0) (ball 0 ρ ∩ {y | 0 ≤ y 0}) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp_contDiffOn hgs
  obtain ⟨r, hr, hrρ, hpos⟩ := exists_radius_pos hρ hgs0 hedge (by
    have h1 : fderivWithin ℝ (fun y => (g y) 0) (ball 0 ρ ∩ {y | 0 ≤ y 0}) 0 =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp D := by
      have hud : UniqueDiffWithinAt ℝ {y : Euc n | 0 ≤ y 0} 0 := by
        have h2 := (𝓡∂ n).uniqueDiffOn 0 (by rw [hrange]; simp)
        rwa [hrange] at h2
      have h3 : UniqueDiffWithinAt ℝ (ball (0 : Euc n) ρ ∩ {y | 0 ≤ y 0}) 0 := by
        rw [inter_comm]
        exact hud.inter (isOpen_ball.mem_nhds (mem_ball_self hρ))
      exact (hcoord.mono inter_subset_right).fderivWithin h3
    rw [h1]
    exact hDe')
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 := hball _ (mem_ball_zero_iff.2 (hy.trans_le hrρ))
  rw [hsymm] at h1
  refine ⟨h1.1, fun hy0 hyb => ?_⟩
  have h2 := hpos y.1 hy hy0
  simp only [g, hsymm] at h2
  exact h2.ne' ((mem_boundary_iff h1.2).1 hyb)

/-- At a boundary point of a sheet the tangent plane has at least the dimension of the sheet. -/
theorem IsBoundarySheet.le_finrank_tangentPlane [NeZero n] {S : Set M} {x : M} (h : IsBoundarySheet n S x) :
    n ≤ Module.finrank ℝ (tangentPlane n S x) := by
  obtain ⟨F, B, W, hB, h0B, hW, rfl, hF, hF', hFe, hFS, -⟩ := h
  set φ := extChartAt (𝓡∂ (n + 1)) (F 0) with hφ
  let g : Euc n → Euc (n + 1) := fun y => φ (F ((𝓡∂ n).symm y))
  let D : Euc n →L[ℝ] Euc (n + 1) := mfderiv (𝓡∂ n) (𝓡∂ (n + 1)) F 0
  have hD : Function.Injective D := hF' 0 h0B
  have hrange : range (𝓡∂ n) = {y : Euc n | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace n
  have hsymm0 : (𝓡∂ n).symm (0 : Euc n) = 0 := by
    have h1 := (𝓡∂ n).left_inv (0 : EuclideanHalfSpace n)
    rwa [modelWithCornersEuclideanHalfSpace_zero] at h1
  have hg0 : g 0 = φ (F 0) := by simp only [g, hsymm0]
  have hFa : ContMDiffAt (𝓡∂ n) (𝓡∂ (n + 1)) ∞ F 0 := hF.contMDiffAt (hB.mem_nhds h0B)
  have hO : B ∩ F ⁻¹' φ.source ∈ 𝓝 (0 : EuclideanHalfSpace n) :=
    inter_mem (hB.mem_nhds h0B) (hFa.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (F 0)).mem_nhds (mem_extChartAt_source (F 0))))
  have hO' : (𝓡∂ n).symm ⁻¹' (B ∩ F ⁻¹' φ.source) ∈ 𝓝 (0 : Euc n) :=
    (𝓡∂ n).continuous_symm.continuousAt.preimage_mem_nhds (by rw [hsymm0]; exact hO)
  set A : Set (Euc n) := {y : Euc n | 0 ≤ y 0} ∩ (𝓡∂ n).symm ⁻¹' (B ∩ F ⁻¹' φ.source) with hA
  have hgD : HasFDerivWithinAt g D A 0 := by
    have h1 : HasFDerivWithinAt g D (range (𝓡∂ n)) ((𝓡∂ n) (0 : EuclideanHalfSpace n)) :=
      (hFa.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [hrange, modelWithCornersEuclideanHalfSpace_zero] at h1
    exact h1.mono inter_subset_left
  have hud : UniqueDiffWithinAt ℝ A 0 := by
    have h2 := (𝓡∂ n).uniqueDiffOn 0 (by rw [hrange]; simp)
    rw [hrange] at h2
    exact h2.inter hO'
  let T : Set (Euc (n + 1)) := φ '' (S ∩ φ.source)
  have himg : g '' A ⊆ T := by
    rintro _ ⟨y, ⟨-, hyB, hys⟩, rfl⟩
    have h1 : F ((𝓡∂ n).symm y) ∈ S ∩ W := by rw [← hFS]; exact ⟨_, hyB, rfl⟩
    exact ⟨_, ⟨h1.1, hys⟩, rfl⟩
  have hspan : Submodule.span ℝ (tangentConeAt ℝ A 0) = ⊤ := by
    have h1 := hud.dense_tangentConeAt
    have h2 : IsClosed (Submodule.span ℝ (tangentConeAt ℝ A 0) : Set (Euc n)) := Submodule.closed_of_finiteDimensional _
    exact SetLike.coe_injective (h2.closure_eq.symm.trans h1.closure_eq)
  have hle : LinearMap.range D.toLinearMap ≤ (Submodule.span ℝ (tangentConeAt ℝ T (φ (F 0))) : Submodule ℝ (Euc (n + 1))) := by
    rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ?_
    have h1 := hgD.mapsTo_tangent_cone hw
    rw [hg0] at h1
    exact tangentConeAt_mono himg h1
  have h1 : Module.finrank ℝ (LinearMap.range D.toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hD]
    exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  have h2 := Submodule.finrank_mono hle
  rw [h1] at h2
  exact h2

end FreeBoundaryYau
