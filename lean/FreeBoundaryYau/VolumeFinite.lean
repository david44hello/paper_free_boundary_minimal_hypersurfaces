-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.ChartLipschitz

/-!
# The volume is finite on compact sets

The volume of a Riemannian manifold with boundary is the Euclidean-normalized Hausdorff measure of its
distance.  Near every point the inverse of the preferred chart is Lipschitz, so this measure is finite on
compact sets.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
private theorem edist_extChartAt_symm_le_of_segment (x : M) {C : ℝ≥0}
    {y z : Euc (n + 1)}
    (ht : segment ℝ y z ⊆ (extChartAt (𝓡∂ (n + 1)) x).target)
    (hC : ∀ w ∈ segment ℝ y z,
      ‖mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1))
        (extChartAt (𝓡∂ (n + 1)) x).symm (range (𝓡∂ (n + 1))) w‖ₑ < C) :
    edist ((extChartAt (𝓡∂ (n + 1)) x).symm y)
      ((extChartAt (𝓡∂ (n + 1)) x).symm z) ≤ C * edist y z := by
  haveI : IsContinuousRiemannianBundle (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) :=
    isContinuousRiemannianBundle (n := n) (M := M)
  let η := ContinuousAffineMap.lineMap (R := ℝ) y z
  let γ := (extChartAt (𝓡∂ (n + 1)) x).symm ∘ η
  have hseg : ⇑η '' Icc 0 1 = segment ℝ y z := by
    simp only [η, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' segment ℝ y z :=
    image_subset_iff.mp hseg.subset
  have hηt : Icc 0 1 ⊆ ⇑η ⁻¹' (extChartAt (𝓡∂ (n + 1)) x).target :=
    hη.trans (preimage_mono ht)
  have η_smooth : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have hlen : riemannianEDist (𝓡∂ (n + 1))
      ((extChartAt (𝓡∂ (n + 1)) x).symm y)
      ((extChartAt (𝓡∂ (n + 1)) x).symm z) ≤
      pathELength (𝓡∂ (n + 1)) γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth hηt
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  have hdist := IsRiemannianManifold.out (I := 𝓡∂ (n + 1)) (M := M)
  first
  | rw [hdist]
  | rw [← hdist]
  apply hlen.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht' ↦ ?_)
  have hcomp : mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1))
        (extChartAt (𝓡∂ (n + 1)) x).symm (range (𝓡∂ (n + 1))) (η t)) ∘L
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hηt ht')
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht'
    · exact hηt.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht'
  have happ : mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1))
        (extChartAt (𝓡∂ (n + 1)) x).symm (range (𝓡∂ (n + 1))) (η t))
      (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) η (Icc 0 1) t 1) :=
    congr($hcomp 1)
  rw [happ]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact (hC (η t) (hη ht')).le
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_bound_mfderivWithin_extChartAt_symm (x : M) :
    ∃ C : ℝ≥0, ∀ᶠ y in 𝓝[range (𝓡∂ (n + 1))] (extChartAt (𝓡∂ (n + 1)) x x),
      ‖mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1))
        (extChartAt (𝓡∂ (n + 1)) x).symm (range (𝓡∂ (n + 1))) y‖ₑ < C := by
  haveI : IsContinuousRiemannianBundle (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) :=
    isContinuousRiemannianBundle (n := n) (M := M)
  first
  | obtain ⟨C, _, hC⟩ :=
      eventually_enorm_mfderivWithin_symm_extChartAt_lt (𝓡∂ (n + 1)) x
    exact ⟨C, hC⟩
  | obtain ⟨C, _, hC⟩ :=
      eventually_eNorm_mfderivWithin_symm_extChartAt_lt (𝓡∂ (n + 1)) x
    exact ⟨C, hC⟩

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the preferred chart at `x` is Lipschitz near the image of `x`. -/
theorem exists_lipschitzOnWith_extChartAt_symm (x : M) :
    ∃ (C : ℝ≥0) (r : ℝ), 0 < r ∧
      ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ range (𝓡∂ (n + 1)) ⊆ (extChartAt (𝓡∂ (n + 1)) x).target ∧
      LipschitzOnWith C (extChartAt (𝓡∂ (n + 1)) x).symm
        (ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ range (𝓡∂ (n + 1))) := by
  let e := extChartAt (𝓡∂ (n + 1)) x
  obtain ⟨C, hC⟩ := exists_bound_mfderivWithin_extChartAt_symm (n := n) x
  let s := {w : Euc (n + 1) |
    ‖mfderivWithin 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1))
      e.symm (range (𝓡∂ (n + 1))) w‖ₑ < C}
  have hs : s ∈ 𝓝[range (𝓡∂ (n + 1))] (e x) := hC
  have ht : e.target ∈ 𝓝[range (𝓡∂ (n + 1))] (e x) := by
    apply extChartAt_target_mem_nhdsWithin
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem ht hs)
  refine ⟨C, r, hr, fun w hw => (hsub hw).1, ?_⟩
  have hconv : Convex ℝ (ball (e x) r ∩ range (𝓡∂ (n + 1))) :=
    (convex_ball (e x) r).inter (𝓡∂ (n + 1)).convex_range
  intro y hy z hz
  have hseg := hconv.segment_subset hy hz
  apply edist_extChartAt_symm_le_of_segment (n := n) x
  · exact fun w hw => (hsub (hseg hw)).1
  · exact fun w hw => (hsub (hseg hw)).2

variable [MeasurableSpace M] [BorelSpace M]

private theorem euclideanHausdorffMeasure_image_lt_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} {a : Euc d} {r : ℝ} {s : Set (Euc d)} {f : Euc d → X} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) (hs : s ⊆ ball a r) :
    μHE[d] (f '' s) < ⊤ := by
  have hH : μH[(d : ℝ)] (f '' s) ≤
      (C : ℝ≥0∞) ^ (d : ℝ) * μH[(d : ℝ)] s := by
    apply hf.hausdorffMeasure_image_le <;> positivity
  have hHE : μHE[d] (f '' s) ≤
      (C : ℝ≥0∞) ^ (d : ℝ) * μHE[d] s := by
    simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul]
    rw [mul_left_comm ((C : ℝ≥0∞) ^ (d : ℝ))]
    exact mul_le_mul_of_nonneg_left hH zero_le
  have he : (μHE[d] : Measure (Euc d)) = volume := by
    exact EuclideanSpace.euclideanHausdorffMeasure_eq_volume d
  refine lt_of_le_of_lt hHE (ENNReal.mul_lt_top ?_ ?_)
  · rw [ENNReal.rpow_natCast, ← ENNReal.coe_pow]
    exact ENNReal.coe_lt_top
  · rw [he]
    exact lt_of_le_of_lt (measure_mono (hs.trans ball_subset_closedBall))
      (isCompact_closedBall a r).measure_lt_top

set_option backward.isDefEq.respectTransparency false in
private theorem image_extChartAt_symm_ball_inter_range_mem_nhds (x : M)
    {r : ℝ} (hr : 0 < r) :
    (extChartAt (𝓡∂ (n + 1)) x).symm ''
      (ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ range (𝓡∂ (n + 1))) ∈ 𝓝 x := by
  let e := extChartAt (𝓡∂ (n + 1)) x
  have he : ContinuousAt e x := by
    obtain ⟨K, t, ht, hK⟩ := exists_lipschitzOnWith_extChartAt (n := n) x
    exact hK.continuousOn.continuousAt ht
  have hsrc : e.source ∈ 𝓝 x := by
    dsimp only [e]
    rw [extChartAt_source]
    exact (chartAt (EuclideanHalfSpace (n + 1)) x).open_source.mem_nhds
      (mem_chart_source _ x)
  have hb : e ⁻¹' ball (e x) r ∈ 𝓝 x :=
    he.preimage_mem_nhds (ball_mem_nhds _ hr)
  refine mem_of_superset (inter_mem hsrc hb) ?_
  rintro y ⟨hy, hby⟩
  refine ⟨e y, ⟨hby, ?_⟩, e.left_inv hy⟩
  exact ⟨chartAt (EuclideanHalfSpace (n + 1)) x y, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The volume is finite on compact sets.** -/
theorem isFiniteMeasureOnCompacts_volume :
    IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M) := by
  haveI : IsLocallyFiniteMeasure (μHE[n + 1] : Measure M) := by
    constructor
    intro x
    obtain ⟨C, r, hr, _, hL⟩ := exists_lipschitzOnWith_extChartAt_symm (n := n) x
    refine ⟨_, image_extChartAt_symm_ball_inter_range_mem_nhds (n := n) x hr, ?_⟩
    exact euclideanHausdorffMeasure_image_lt_top
      (a := extChartAt (𝓡∂ (n + 1)) x x) (r := r) hL inter_subset_left
  infer_instance

end FreeBoundaryYau
