-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The chart is Lipschitz for the Riemannian distance

Near a point of a Riemannian manifold the preferred chart is Lipschitz, so it does not increase
Hausdorff dimensions.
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

omit [IsRiemannianManifold (𝓡∂ (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem isContinuousRiemannianBundle [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] :
    IsContinuousRiemannianBundle (Euc (n + 1)) (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)).exists_contMDiff
  exact ⟨g, hg.continuous, hg'⟩

set_option backward.isDefEq.respectTransparency false in
/-- A path that stays in the set where the derivative of the chart is at most `C` has an image in
the chart whose end points have distance at most `C` times its length. -/
theorem enorm_extChartAt_sub_le {x : M} {C : ℝ≥0} {u : Set M}
    (hu : ∀ y ∈ u, ‖mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) y‖ₑ < C)
    (hsrc : u ⊆ (chartAt (EuclideanHalfSpace (n + 1)) x).source) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡∂ (n + 1)) 1 γ) (hγu : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ u) :
    ‖extChartAt (𝓡∂ (n + 1)) x (γ 1) - extChartAt (𝓡∂ (n + 1)) x (γ 0)‖ₑ ≤
      C * pathELength (𝓡∂ (n + 1)) γ 0 1 := by
  have : IsContinuousRiemannianBundle (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := isContinuousRiemannianBundle
  let γ' : ℝ → Euc (n + 1) := extChartAt (𝓡∂ (n + 1)) x ∘ γ
  have hC : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) 1 γ' (Icc 0 1) :=
    contMDiffOn_extChartAt.comp (I' := 𝓡∂ (n + 1))
      (t := (chartAt (EuclideanHalfSpace (n + 1)) x).source) hγ.contMDiffOn
      (fun t' ht' => hsrc (hγu t' ht'))
  calc
    ‖γ' 1 - γ' 0‖ₑ
    _ ≤ ∫⁻ t' in Icc 0 1, ‖derivWithin γ' (Icc 0 1) t'‖ₑ := by
      apply eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
      rwa [← contMDiffOn_iff_contDiffOn]
    _ = ∫⁻ t' in Icc 0 1, ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) γ' (Icc 0 1) t' 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t' in Icc 0 1, C * ‖mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t' 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc (fun t' ht' => ?_)
      have h1 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) γ' (Icc 0 1) t' =
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) (γ t')) ∘L
            (mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t') := by
        apply mfderiv_comp_mfderivWithin
        · exact mdifferentiableAt_extChartAt (hsrc (hγu t' ht'))
        · exact (hγ.mdifferentiable one_ne_zero).mdifferentiableOn _ ht'
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht'
      have h2 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) γ' (Icc 0 1) t' 1 =
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) (γ t'))
            (mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t' 1) := congr($h1 1)
      rw [h2]
      apply (ContinuousLinearMap.le_opENorm _ _).trans
      gcongr
      exact (hu _ (hγu t' ht')).le
    _ = C * pathELength (𝓡∂ (n + 1)) γ 0 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]

set_option backward.isDefEq.respectTransparency false in
/-- The preferred chart at `x` is Lipschitz near `x`. -/
theorem exists_lipschitzOnWith_extChartAt (x : M) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith C (extChartAt (𝓡∂ (n + 1)) x) t := by
  have : IsContinuousRiemannianBundle (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := isContinuousRiemannianBundle
  obtain ⟨C, C_pos, hC⟩ := eventually_eNorm_mfderiv_extChartAt_lt (𝓡∂ (n + 1)) x
  have hu := Filter.inter_mem hC (chart_source_mem_nhds (EuclideanHalfSpace (n + 1)) x)
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.1 hu
  -- a radius with `δ + 2 δ ≤ r`
  set δ : ℝ≥0∞ := r / 3 with hδ
  have hδ0 : 0 < δ := ENNReal.div_pos hr.ne' (by simp)
  have h3 : δ + (δ + δ) = r := by rw [hδ, ← add_assoc, ENNReal.add_thirds]
  refine ⟨C, Metric.eball x δ, Metric.eball_mem_nhds x hδ0, fun y hy z hz => ?_⟩
  have hyz : edist y z < δ + δ := by
    refine (edist_triangle_right y z x).trans_lt (ENNReal.add_lt_add ?_ ?_)
    exacts [hy, hz]
  -- a bound for every length of a path that is only a little longer than the distance
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have ha' : edist y z < a / C := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast C_pos.ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact ha
  have hlt : riemannianEDist (𝓡∂ (n + 1)) y z < min (a / C) (δ + δ) := by
    rw [← IsRiemannianManifold.out (I := 𝓡∂ (n + 1)) y z]
    exact lt_min ha' hyz
  obtain ⟨γ, hγ0, hγ1, hγs, hγl, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  have hγu : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.eball x r := by
    intro t ht
    have h1 : edist y (γ t) < δ + δ := by
      rw [IsRiemannianManifold.out (I := 𝓡∂ (n + 1)) y (γ t), ← hγ0]
      calc riemannianEDist (𝓡∂ (n + 1)) (γ 0) (γ t)
          ≤ pathELength (𝓡∂ (n + 1)) γ 0 t :=
            riemannianEDist_le_pathELength hγs.contMDiffOn rfl rfl ht.1
        _ ≤ pathELength (𝓡∂ (n + 1)) γ 0 1 := pathELength_mono le_rfl ht.2
        _ < δ + δ := hγl.trans_le (min_le_right _ _)
    rw [Metric.mem_eball, edist_comm, ← h3]
    refine (edist_triangle x y (γ t)).trans_lt (ENNReal.add_lt_add ?_ h1)
    rw [edist_comm]
    exact hy
  have h := enorm_extChartAt_sub_le (x := x) (C := C) (u := Metric.eball x r)
    (fun w hw => (hball hw).1) (fun w hw => (hball hw).2) hγs hγu
  rw [hγ0, hγ1] at h
  rw [edist_comm, eDist_eq_eNorm_sub]
  refine h.trans ?_
  calc (C : ℝ≥0∞) * pathELength (𝓡∂ (n + 1)) γ 0 1 ≤ C * (a / C) := by
        gcongr
        exact hγl.le.trans (min_le_left _ _)
    _ ≤ a := ENNReal.mul_div_le

end FreeBoundaryYau
