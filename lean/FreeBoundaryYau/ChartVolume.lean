-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.ChartFrame

/-!
# The volume in a chart

The volume of a Riemannian manifold is the Euclidean-normalized Hausdorff measure of its distance.  In the
preferred chart it has the density `|δ|⁻¹`, where `δ` is the determinant of an orthonormal frame.  The chart,
composed with the inverse of the frame at a point, is almost an isometry near this point.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module VectorField Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FreeBoundaryYau

section Measures

/-- A measure that is bounded by another one near each point of an open set is bounded by it in this set. -/
theorem measure_le_of_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ ν : Measure X} {O : Set X}
    (h : ∀ x ∈ O, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ B ⊆ U, MeasurableSet B → μ B ≤ ν B) {B : Set X} (hBO : B ⊆ O)
    (hB : MeasurableSet B) : μ B ≤ ν B := by
  choose! U hU hxU hle using h
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : O => U x) fun x => hU x x.2
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have hB0 : B = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h1 : x ∈ ⋃ i : O, U i := mem_iUnion.2 ⟨⟨x, hBO hx⟩, hxU x (hBO hx)⟩
      rw [← ht] at h1
      simp at h1
    simp [hB0]
  obtain ⟨s, rfl⟩ := htc.exists_eq_range hne
  set D := disjointed fun k => U (s k) with hDdef
  have hD : ∀ k, MeasurableSet (D k) := fun k =>
    MeasurableSet.disjointed (fun k => (hU _ (s k).2).measurableSet) k
  have hcov : B = ⋃ k, B ∩ D k := by
    rw [← inter_iUnion, iUnion_disjointed, eq_comm, inter_eq_left]
    intro x hx
    have h1 : x ∈ ⋃ i : O, U i := mem_iUnion.2 ⟨⟨x, hBO hx⟩, hxU x (hBO hx)⟩
    rw [← ht, biUnion_range] at h1
    exact h1
  have hdisj : Pairwise (Function.onFun Disjoint fun k => B ∩ D k) := fun i j hij =>
    (disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right
  rw [hcov, measure_iUnion hdisj fun k => hB.inter (hD k), measure_iUnion hdisj fun k => hB.inter (hD k)]
  exact ENNReal.tsum_le_tsum fun k => hle _ (s k).2 _
    (inter_subset_right.trans (disjointed_subset _ k)) (hB.inter (hD k))

theorem le_of_forall_pow_mul {a b : ℝ≥0∞} (k : ℕ) (h : ∀ τ : ℝ≥0, 1 < τ → a ≤ (τ : ℝ≥0∞) ^ k * b) :
    a ≤ b := by
  have ht : Tendsto (fun τ : ℝ≥0 => (τ : ℝ≥0∞) ^ k * b) (𝓝[>] 1) (𝓝 b) := by
    have h1 : Tendsto (fun τ : ℝ≥0 => (τ : ℝ≥0∞) ^ k) (𝓝[>] 1) (𝓝 1) := by
      have h2 := ((ENNReal.continuous_pow k).comp ENNReal.continuous_coe).tendsto (1 : ℝ≥0)
      simp only [Function.comp_apply, ENNReal.coe_one, one_pow] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero) (b := b)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun τ hτ => h τ hτ)

theorem euclideanHausdorffMeasure_image_le {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {d : ℕ} {s : Set X} {f : X → Y} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s) : μHE[d] (f '' s) ≤ (C : ℝ≥0∞) ^ d * μHE[d] s := by
  have hH : μH[(d : ℝ)] (f '' s) ≤ (C : ℝ≥0∞) ^ d * μH[(d : ℝ)] s := by
    have h := hf.hausdorffMeasure_image_le (d := d) d.cast_nonneg
    rwa [ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hH zero_le

end Measures

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (n) in
/-- The part of the chart image of the interior that is mapped to `U`. -/
def frameDomain (x : M) (U : Set M) : Set (Euc (n + 1)) := {z ∈ chartInterior n x | chartInv x z ∈ U}

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

theorem isOpen_frameDomain (x : M) {U : Set M} (hU : IsOpen U) : IsOpen (frameDomain n x U) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [(isOpen_chartInterior x).mem_nhds hz.1,
    (contMDiffAt_chartInv hz.1).continuousAt.preimage_mem_nhds (hU.mem_nhds hz.2)] with w h1 h2
  exact ⟨h1, h2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem chart_chartInv {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) :
    extChartAt (𝓡∂ (n + 1)) x (chartInv x z) = z := (extChartAt (𝓡∂ (n + 1)) x).right_inv hz.1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem chartInv_mem_source {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) :
    chartInv x z ∈ (extChartAt (𝓡∂ (n + 1)) x).source := (extChartAt (𝓡∂ (n + 1)) x).map_target hz.1

/-- `b ↦ ∑ b i • e i`, for the frame `e` in the preferred chart at `x`. -/
def chartFrameMap (x : M) (e : Fin (n + 1) → Field n M) (z : Euc (n + 1)) : Euc (n + 1) →L[ℝ] Euc (n + 1) :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (pull x (e i) z)

theorem chartFrameMap_apply (x : M) (e : Fin (n + 1) → Field n M) (z b : Euc (n + 1)) :
    chartFrameMap x e z b = ∑ i, b i • pull x (e i) z := by
  simp [chartFrameMap]

theorem det_chartFrameMap (x : M) (e : Fin (n + 1) → Field n M) (z : Euc (n + 1)) :
    LinearMap.det (chartFrameMap x e z : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = frameDet x e z := by
  have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det_comp
    (chartFrameMap x e z : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  rw [Basis.det_self, mul_one] at h
  rw [← h]
  unfold frameDet
  congr 1
  funext i
  simp [chartFrameMap_apply, Pi.single_apply]

theorem continuousAt_chartFrameMap {x : M} {U : Set M} {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) {z : Euc (n + 1)} (hz : z ∈ frameDomain n x U) :
    ContinuousAt (chartFrameMap x e) z := by
  rw [continuousAt_clm_apply]
  intro b
  simp only [chartFrameMap_apply]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h1 : ContinuousAt (fun q => b i • pull x (e i) q) z :=
    (contDiffAt_pull hz.1 (hesm i _ hz.2)).continuousAt.const_smul (b i)
  exact h1

theorem continuousAt_frameDet {x : M} {U : Set M} {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) {z : Euc (n + 1)} (hz : z ∈ frameDomain n x U) :
    ContinuousAt (frameDet x e) z :=
  (continuous_basis_det _).continuousAt.comp
    (continuousAt_pi.2 fun i => (contDiffAt_pull hz.1 (hesm i _ hz.2)).continuousAt)

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

theorem norm_mfderiv_chartFrameMap {x : M} {e : Fin (n + 1) → Field n M} {z : Euc (n + 1)}
    (hz : z ∈ chartInterior n x) (he : Orthonormal ℝ fun i => e i (chartInv x z)) (b : Euc (n + 1)) :
    ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z (chartFrameMap x e z b)‖ = ‖b‖ := by
  have h1 : mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z (chartFrameMap x e z b) =
      (frameBasis he).repr.symm b := by
    rw [chartFrameMap_apply]
    refine (map_sum (mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z) _ _).trans ?_
    rw [← OrthonormalBasis.sum_repr_symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (map_smul (mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z) _ _).trans ?_
    rw [mfderiv_pull hz, frameBasis_apply]
  rw [h1, LinearIsometryEquiv.norm_map]

/-- Near `z₀` the norm of the metric is almost constant in the chart. -/
theorem eventually_norm_le {x : M} {U : Set M} (hU : IsOpen U) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y)
    {z₀ : Euc (n + 1)} (hz₀ : z₀ ∈ frameDomain n x U) (L : Euc (n + 1) ≃L[ℝ] Euc (n + 1))
    (hL : (L : Euc (n + 1) →L[ℝ] Euc (n + 1)) = chartFrameMap x e z₀) {τ : ℝ≥0} (hτ : 1 < τ) :
    ∀ᶠ z in 𝓝 z₀, z ∈ frameDomain n x U ∧ ∀ u : Euc (n + 1),
      ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z u‖ ≤ τ * ‖L.symm u‖ ∧
      ‖L.symm u‖ ≤ τ * ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z u‖ := by
  have hτ' : (1 : ℝ) < τ := by exact_mod_cast hτ
  have hτ0 : (0 : ℝ) < τ := one_pos.trans hτ'
  have hη : (0 : ℝ) < 1 - (τ : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hτ')
  have hcont : Tendsto (fun z => ‖(L.symm : Euc (n + 1) →L[ℝ] Euc (n + 1)).comp (chartFrameMap x e z) -
      ContinuousLinearMap.id ℝ _‖) (𝓝 z₀) (𝓝 0) := by
    have h1 : ContinuousAt (fun z => ‖(L.symm : Euc (n + 1) →L[ℝ] Euc (n + 1)).comp (chartFrameMap x e z) -
        ContinuousLinearMap.id ℝ _‖) z₀ :=
      ((continuousAt_const.clm_comp (continuousAt_chartFrameMap hesm hz₀)).sub continuousAt_const).norm
    have h2 : (L.symm : Euc (n + 1) →L[ℝ] Euc (n + 1)).comp (chartFrameMap x e z₀) =
        ContinuousLinearMap.id ℝ _ := by
      rw [← hL]
      ext1 v
      simp
    have h3 := h1.tendsto
    rw [h2, sub_self, norm_zero] at h3
    exact h3
  filter_upwards [(isOpen_frameDomain x hU).mem_nhds hz₀, hcont.eventually (gt_mem_nhds hη)] with z hz hzη
  refine ⟨hz, fun u => ?_⟩
  have hdet : LinearMap.det (chartFrameMap x e z : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) ≠ 0 := by
    rw [det_chartFrameMap]
    exact frameDet_ne_zero hz.1 (heon _ hz.2)
  obtain ⟨b, rfl⟩ : ∃ b, chartFrameMap x e z b = u :=
    ((chartFrameMap x e z : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)).equivOfDetNeZero hdet).surjective u
  rw [norm_mfderiv_chartFrameMap hz.1 (heon _ hz.2)]
  have h1 : ‖L.symm (chartFrameMap x e z b) - b‖ ≤ (1 - (τ : ℝ)⁻¹) * ‖b‖ :=
    (((L.symm : Euc (n + 1) →L[ℝ] Euc (n + 1)).comp (chartFrameMap x e z) -
      ContinuousLinearMap.id ℝ _).le_opNorm b).trans
        (mul_le_mul_of_nonneg_right hzη.le (norm_nonneg b))
  have hi : (τ : ℝ) * (τ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
  constructor
  · have h2 : ‖b‖ ≤ ‖L.symm (chartFrameMap x e z b)‖ + ‖L.symm (chartFrameMap x e z b) - b‖ := by
      have := norm_sub_norm_le (L.symm (chartFrameMap x e z b)) (L.symm (chartFrameMap x e z b) - b)
      rw [sub_sub_cancel] at this
      have h4 := norm_sub_le (L.symm (chartFrameMap x e z b)) (L.symm (chartFrameMap x e z b) - b)
      rwa [sub_sub_cancel] at h4
    have h3 : (τ : ℝ)⁻¹ * ‖b‖ ≤ ‖L.symm (chartFrameMap x e z b)‖ := by linarith
    calc ‖b‖ = τ * ((τ : ℝ)⁻¹ * ‖b‖) := by rw [← mul_assoc, hi, one_mul]
      _ ≤ τ * ‖L.symm (chartFrameMap x e z b)‖ := mul_le_mul_of_nonneg_left h3 hτ0.le
  · have h2 : ‖L.symm (chartFrameMap x e z b)‖ ≤ ‖L.symm (chartFrameMap x e z b) - b‖ + ‖b‖ := by
      have h4 := norm_add_le (L.symm (chartFrameMap x e z b) - b) b
      rwa [sub_add_cancel] at h4
    have h5 : 2 - (τ : ℝ)⁻¹ ≤ τ := by
      have h6 : 0 ≤ ((τ : ℝ) - 1) ^ 2 * (τ : ℝ)⁻¹ := by positivity
      have h7 : ((τ : ℝ) - 1) ^ 2 * (τ : ℝ)⁻¹ = τ * (τ * (τ : ℝ)⁻¹) - 2 * (τ * (τ : ℝ)⁻¹) + (τ : ℝ)⁻¹ := by
        ring
      rw [h7, hi] at h6
      linarith
    nlinarith [norm_nonneg b]

section Distance

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The derivatives of the chart and of its inverse are inverse to each other. -/
theorem mfderiv_chartInv_chart {x : M} {y : M} (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (hyi : extChartAt (𝓡∂ (n + 1)) x y ∈ chartInterior n x) (w : TangentSpace (𝓡∂ (n + 1)) y) :
    mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (extChartAt (𝓡∂ (n + 1)) x y)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) y w) = w := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ (n + 1)) hy
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hyi.2)] at h
  exact congrArg (fun T => T w) h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
theorem norm_tangent_congr {y y' : M} (h : y' = y) (w : Euc (n + 1)) :
    ‖(show TangentSpace (𝓡∂ (n + 1)) y' from w)‖ = ‖(show TangentSpace (𝓡∂ (n + 1)) y from w)‖ := by
  subst h
  rfl

variable [IsRiemannianManifold (𝓡∂ (n + 1)) M]

set_option backward.isDefEq.respectTransparency false in
omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The inverse chart does not increase distances by more than the factor `τ`. -/
theorem edist_chartInv_le {x : M} {N : Set (Euc (n + 1))} (hN : Convex ℝ N) (hNx : N ⊆ chartInterior n x)
    (L : Euc (n + 1) ≃L[ℝ] Euc (n + 1)) {τ : ℝ≥0}
    (h : ∀ z ∈ N, ∀ u : Euc (n + 1),
      ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z u‖ ≤ τ * ‖L.symm u‖)
    {a b : Euc (n + 1)} (ha : a ∈ N) (hb : b ∈ N) :
    edist (chartInv x a) (chartInv x b) ≤ τ * edist (L.symm a) (L.symm b) := by
  let η : ℝ → Euc (n + 1) := AffineMap.lineMap a b
  have hη : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ N := fun t ht => hN.lineMap_mem ha hb ht
  have hηs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) 1 η := by
    rw [contMDiff_iff_contDiff]
    have h0 : η = fun t => t • (b - a) + a := funext fun t => AffineMap.lineMap_apply_module' a b t
    rw [h0]
    fun_prop
  have hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)) 1 (chartInv x ∘ η) (Icc 0 1) := fun t ht =>
    (((contMDiffAt_chartInv (hNx (hη t ht))).of_le (by simp)).comp t hηs.contMDiffAt).contMDiffWithinAt
  rw [IsRiemannianManifold.out (I := 𝓡∂ (n + 1)) (chartInv x a) (chartInv x b)]
  refine (riemannianEDist_le_pathELength hγ (by simp [η]) (by simp [η]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) (chartInv x ∘ η) (Icc 0 1) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, τ * ‖L.symm (b - a)‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
          (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
        have h1 : mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) (chartInv x ∘ η) (Icc 0 1) t =
            (mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (η t)).comp
              (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) η (Icc 0 1) t) :=
          mfderiv_comp_mfderivWithin t
            ((contMDiffAt_chartInv (hNx (hη t ht))).mdifferentiableAt (by simp))
            (hηs.mdifferentiable (by simp) t).mdifferentiableWithinAt hu
        have h2 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) η (Icc 0 1) t (1 : ℝ) = b - a := by
          rw [mfderivWithin_eq_fderivWithin]
          have h3 := (AffineMap.hasDerivWithinAt_lineMap (a := a) (b := b) (s := Icc (0 : ℝ) 1)
            (x := t)).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
          have h4 : fderivWithin ℝ η (Icc 0 1) t (1 : ℝ) = b - a := by
            rw [show fderivWithin ℝ η (Icc 0 1) t = _ from h3]; simp
          exact h4
        have h5 : mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) (chartInv x ∘ η) (Icc 0 1) t (1 : ℝ) =
            mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (η t) (b - a) := by
          rw [h1, ← h2]; rfl
        have h6 := h (η t) (hη t ht) (b - a)
        calc ‖mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) (chartInv x ∘ η) (Icc 0 1) t (1 : ℝ)‖ₑ
            = ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (η t) (b - a)‖ₑ := by rw [h5]
          _ = ENNReal.ofReal ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (η t) (b - a)‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (τ * ‖L.symm (b - a)‖) := ENNReal.ofReal_le_ofReal h6
          _ = τ * ‖L.symm (b - a)‖ₑ := by
              rw [ENNReal.ofReal_mul τ.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    _ = τ * edist (L.symm a) (L.symm b) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, edist_comm,
          eDist_eq_eNorm_sub, map_sub]

set_option backward.isDefEq.respectTransparency false in
omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [IsRiemannianManifold (𝓡∂ (n + 1)) M] in
/-- The chart does not increase the length of a path by more than the factor `τ`. -/
theorem enorm_chart_sub_le {x : M} (L : Euc (n + 1) ≃L[ℝ] Euc (n + 1)) {τ : ℝ≥0} {u : Set M}
    (hu : ∀ y ∈ u, y ∈ (extChartAt (𝓡∂ (n + 1)) x).source ∧ extChartAt (𝓡∂ (n + 1)) x y ∈ chartInterior n x ∧
      ∀ v : Euc (n + 1), ‖L.symm v‖ ≤
        τ * ‖mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) (extChartAt (𝓡∂ (n + 1)) x y) v‖)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡∂ (n + 1)) 1 γ) (hγu : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ u) :
    ‖L.symm (extChartAt (𝓡∂ (n + 1)) x (γ 1)) - L.symm (extChartAt (𝓡∂ (n + 1)) x (γ 0))‖ₑ ≤
      τ * pathELength (𝓡∂ (n + 1)) γ 0 1 := by
  let γ' : ℝ → Euc (n + 1) := extChartAt (𝓡∂ (n + 1)) x ∘ γ
  have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source := fun t ht => by
    have h1 := (hu _ (hγu t ht)).1
    rwa [extChartAt_source] at h1
  have hC : ContDiffOn ℝ 1 γ' (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp (I' := 𝓡∂ (n + 1))
      (t := (chartAt (EuclideanHalfSpace (n + 1)) x).source) hγ.contMDiffOn hsrc
  have hLC : ContDiffOn ℝ 1 (fun t => L.symm (γ' t)) (Icc 0 1) := L.symm.contDiff.comp_contDiffOn hC
  refine (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hLC zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hun := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) t ht
  have h1 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) γ' (Icc 0 1) t =
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) (γ t)).comp
        (mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t) :=
    mfderiv_comp_mfderivWithin t (mdifferentiableAt_extChartAt (hsrc t ht))
      (hγ.mdifferentiable (by simp) t).mdifferentiableWithinAt hun.uniqueMDiffWithinAt
  set w := mfderivWithin 𝓘(ℝ) (𝓡∂ (n + 1)) γ (Icc 0 1) t (1 : ℝ) with hw
  have h2 : derivWithin γ' (Icc 0 1) t =
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) (γ t) w := by
    have h2a : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, Euc (n + 1)) γ' (Icc 0 1) t (1 : ℝ) = derivWithin γ' (Icc 0 1) t := by
      rw [mfderivWithin_eq_fderivWithin]
      exact fderivWithin_derivWithin (𝕜 := ℝ) (f := γ') (s := Icc 0 1) (x := t)
    exact h2a.symm.trans (congrArg (fun T => T (1 : ℝ)) h1)
  have h3 : derivWithin (fun t => L.symm (γ' t)) (Icc 0 1) t = L.symm (derivWithin γ' (Icc 0 1) t) :=
    ((L.symm : Euc (n + 1) →L[ℝ] Euc (n + 1)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hC.differentiableOn (by simp) t ht).hasDerivWithinAt)).derivWithin hun
  obtain ⟨hs, hi, hn⟩ := hu _ (hγu t ht)
  have h4 := hn (derivWithin γ' (Icc 0 1) t)
  rw [h2] at h4
  have h5 := mfderiv_chartInv_chart hs hi w
  rw [h3, h2, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul τ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  congr 1
  refine Eq.trans ?_ (ofReal_norm w)
  exact (congrArg (fun v => ENNReal.ofReal ‖v‖) h5).trans
    (congrArg ENNReal.ofReal (norm_tangent_congr ((extChartAt (𝓡∂ (n + 1)) x).left_inv hs) w))

/-- **The chart is almost an isometry** near `z₀`, after composition with the inverse of the frame at `z₀`. -/
theorem exists_almost_isometry {x : M} {U : Set M} (hU : IsOpen U) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y)
    {z₀ : Euc (n + 1)} (hz₀ : z₀ ∈ frameDomain n x U) {τ : ℝ≥0} (hτ : 1 < τ) :
    ∃ L : Euc (n + 1) ≃L[ℝ] Euc (n + 1), (L : Euc (n + 1) →L[ℝ] Euc (n + 1)) = chartFrameMap x e z₀ ∧
      ∃ N, IsOpen N ∧ z₀ ∈ N ∧ N ⊆ frameDomain n x U ∧
        (∀ a ∈ N, ∀ b ∈ N, edist (chartInv x a) (chartInv x b) ≤ τ * edist (L.symm a) (L.symm b) ∧
          edist (L.symm a) (L.symm b) ≤ τ * edist (chartInv x a) (chartInv x b)) ∧
        ∀ z ∈ N, |frameDet x e z|⁻¹ ≤ τ * |frameDet x e z₀|⁻¹ ∧
          |frameDet x e z₀|⁻¹ ≤ τ * |frameDet x e z|⁻¹ := by
  have hδ : frameDet x e z₀ ≠ 0 := frameDet_ne_zero hz₀.1 (heon _ hz₀.2)
  have hdet : (chartFrameMap x e z₀).det ≠ 0 := by
    change LinearMap.det (chartFrameMap x e z₀ : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) ≠ 0
    rwa [det_chartFrameMap]
  let L := (chartFrameMap x e z₀).toContinuousLinearEquivOfDetNeZero hdet
  have hL : (L : Euc (n + 1) →L[ℝ] Euc (n + 1)) = chartFrameMap x e z₀ :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet
  have hτ' : (1 : ℝ) < τ := by exact_mod_cast hτ
  have hρ0 : 0 < |frameDet x e z₀|⁻¹ := inv_pos.2 (abs_pos.2 hδ)
  have hρ : ContinuousAt (fun z => |frameDet x e z|⁻¹) z₀ :=
    ((continuousAt_frameDet hesm hz₀).abs).inv₀ (abs_ne_zero.2 hδ)
  have hev := ((eventually_norm_le hU hesm heon hz₀ L hL hτ).and
    ((hρ.eventually_lt continuousAt_const (lt_mul_left hρ0 hτ')).and
      ((continuousAt_const (y := |frameDet x e z₀|⁻¹)).eventually_lt (continuousAt_const.mul hρ)
        (lt_mul_left hρ0 hτ'))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨L, hL, ?_⟩
  -- a neighborhood in the manifold
  set V := (extChartAt (𝓡∂ (n + 1)) x).source ∩ extChartAt (𝓡∂ (n + 1)) x ⁻¹' ball z₀ r with hVdef
  have hVo : IsOpen V :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  have hx₀ : chartInv x z₀ ∈ V :=
    ⟨chartInv_mem_source hz₀.1, by rw [mem_preimage, chart_chartInv hz₀.1]; exact mem_ball_self hr⟩
  obtain ⟨R, hR, hRV⟩ := EMetric.mem_nhds_iff.1 (hVo.mem_nhds hx₀)
  set δ : ℝ≥0∞ := R / 3 with hδdef
  have hδ0 : 0 < δ := ENNReal.div_pos hR.ne' (by simp)
  have h3 : δ + (δ + δ) = R := by rw [hδdef, ← add_assoc, ENNReal.add_thirds]
  refine ⟨ball z₀ r ∩ frameDomain n x (Metric.eball (chartInv x z₀) δ),
    isOpen_ball.inter (isOpen_frameDomain x Metric.isOpen_eball),
    ⟨mem_ball_self hr, hz₀.1, Metric.mem_eball_self hδ0⟩, fun z hz => (hball z hz.1).1.1,
    fun a ha b hb => ⟨?_, ?_⟩, fun z hz => ⟨(hball z hz.1).2.1.le, (hball z hz.1).2.2.le⟩⟩
  · exact edist_chartInv_le (convex_ball z₀ r) (fun z hz => (hball z hz).1.1.1) L
      (fun z hz u => ((hball z hz).1.2 u).1) ha.1 hb.1
  · -- paths that are only a little longer than the distance stay in `V`
    refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    have hτ0 : (τ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hτ).ne'
    have hs' : edist (chartInv x a) (chartInv x b) < s / τ := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hτ0) (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact hs
    have hab : edist (chartInv x a) (chartInv x b) < δ + δ :=
      (edist_triangle_right _ _ (chartInv x z₀)).trans_lt (ENNReal.add_lt_add ha.2.2 hb.2.2)
    have hlt : riemannianEDist (𝓡∂ (n + 1)) (chartInv x a) (chartInv x b) < min (s / τ) (δ + δ) := by
      rw [← IsRiemannianManifold.out (I := 𝓡∂ (n + 1))]
      exact lt_min hs' hab
    obtain ⟨γ, hγ0, hγ1, hγs, hγl, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hγu : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := by
      intro t ht
      refine hRV ?_
      have h1 : edist (chartInv x a) (γ t) < δ + δ := by
        rw [IsRiemannianManifold.out (I := 𝓡∂ (n + 1)) (chartInv x a) (γ t), ← hγ0]
        calc riemannianEDist (𝓡∂ (n + 1)) (γ 0) (γ t)
            ≤ pathELength (𝓡∂ (n + 1)) γ 0 t := riemannianEDist_le_pathELength hγs.contMDiffOn rfl rfl ht.1
          _ ≤ pathELength (𝓡∂ (n + 1)) γ 0 1 := pathELength_mono le_rfl ht.2
          _ < δ + δ := hγl.trans_le (min_le_right _ _)
      rw [Metric.mem_eball, edist_comm, ← h3]
      refine (edist_triangle _ (chartInv x a) (γ t)).trans_lt (ENNReal.add_lt_add ?_ h1)
      rw [edist_comm]
      exact ha.2.2
    have h := enorm_chart_sub_le L (τ := τ) (u := V)
      (fun y hy => ⟨hy.1, (hball _ hy.2).1.1.1, fun v => ((hball _ hy.2).1.2 v).2⟩) hγs hγu
    rw [hγ0, hγ1, chart_chartInv ha.2.1, chart_chartInv hb.2.1] at h
    rw [edist_comm, eDist_eq_eNorm_sub]
    refine h.trans ?_
    calc (τ : ℝ≥0∞) * pathELength (𝓡∂ (n + 1)) γ 0 1 ≤ τ * (s / τ) := by
          gcongr
          exact hγl.le.trans (min_le_left _ _)
      _ ≤ s := ENNReal.mul_div_le

end Distance

section Volume

variable [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- The set function `B ↦ volume (B in the chart)` as a measure on Euclidean space. -/
def chartMeasure (x : M) (U : Set M) : Measure (Euc (n + 1)) :=
  Measure.map (extChartAt (𝓡∂ (n + 1)) x)
    ((μHE[n + 1] : Measure M).restrict (chartInv x '' frameDomain n x U))

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [IsRiemannianManifold (𝓡∂ (n + 1)) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem image_frameDomain (x : M) {U : Set M} {B : Set (Euc (n + 1))} (hB : B ⊆ frameDomain n x U) :
    chartInv x '' B = (extChartAt (𝓡∂ (n + 1)) x).source ∩ extChartAt (𝓡∂ (n + 1)) x ⁻¹' B := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨chartInv_mem_source (hB hz).1, by rw [mem_preimage, chart_chartInv (hB hz).1]; exact hz⟩
  · rintro ⟨hy, hyB⟩
    exact ⟨_, hyB, (extChartAt (𝓡∂ (n + 1)) x).left_inv hy⟩

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [IsRiemannianManifold (𝓡∂ (n + 1)) M]
  [MeasurableSpace M] [BorelSpace M] in
theorem isOpen_image_frameDomain (x : M) {U : Set M} (hU : IsOpen U) :
    IsOpen (chartInv x '' frameDomain n x U) := by
  rw [image_frameDomain x subset_rfl]
  exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    (isOpen_frameDomain x hU)

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [IsRiemannianManifold (𝓡∂ (n + 1)) M] in
theorem aemeasurable_chart (x : M) {U : Set M} (hU : IsOpen U) :
    AEMeasurable (extChartAt (𝓡∂ (n + 1)) x)
      ((μHE[n + 1] : Measure M).restrict (chartInv x '' frameDomain n x U)) := by
  refine ContinuousOn.aemeasurable ?_ (isOpen_image_frameDomain x hU).measurableSet
  refine (continuousOn_extChartAt x).mono ?_
  rw [image_frameDomain x subset_rfl]
  exact inter_subset_left

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [IsRiemannianManifold (𝓡∂ (n + 1)) M] in
theorem chartMeasure_apply (x : M) {U : Set M} (hU : IsOpen U) {B : Set (Euc (n + 1))}
    (hB : MeasurableSet B) :
    chartMeasure x U B = μHE[n + 1] (chartInv x '' (B ∩ frameDomain n x U)) := by
  unfold chartMeasure
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_chart x hU) hB,
    Measure.restrict_apply' (isOpen_image_frameDomain x hU).measurableSet,
    image_frameDomain x subset_rfl, image_frameDomain x inter_subset_right]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage]
  tauto

/-- **The volume in the chart** has the density `|δ|⁻¹`. -/
theorem chartMeasure_eq (x : M) {U : Set M} (hU : IsOpen U) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y) :
    chartMeasure x U = (volume.restrict (frameDomain n x U)).withDensity
      fun z => ENNReal.ofReal |frameDet x e z|⁻¹ := by
  set O := frameDomain n x U with hO
  have hOo : IsOpen O := isOpen_frameDomain x hU
  set ν := (volume.restrict O).withDensity fun z => ENNReal.ofReal |frameDet x e z|⁻¹ with hν
  -- the comparison near a point
  have key : ∀ τ : ℝ≥0, 1 < τ → ∀ z₀ ∈ O, ∃ N, IsOpen N ∧ z₀ ∈ N ∧ ∀ B ⊆ N, MeasurableSet B →
      chartMeasure x U B ≤ (τ : ℝ≥0∞) ^ (n + 2) * ν B ∧ ν B ≤ (τ : ℝ≥0∞) ^ (n + 2) * chartMeasure x U B := by
    intro τ hτ z₀ hz₀
    obtain ⟨L, hL, N, hN, hz₀N, hNO, hd, hdens⟩ := exists_almost_isometry hU hesm heon hz₀ hτ
    refine ⟨N, hN, hz₀N, fun B hBN hB => ?_⟩
    have hBO : B ⊆ O := hBN.trans hNO
    set D := ENNReal.ofReal |frameDet x e z₀|⁻¹ with hD
    have himg : (μHE[n + 1] : Measure (Euc (n + 1))) (L.symm '' B) = D * volume B := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.addHaar_image_continuousLinearEquiv]
      congr 2
      have h1 : LinearMap.det (L.symm : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) *
          LinearMap.det (L : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = 1 :=
        LinearEquiv.det_symm_mul_det L.toLinearEquiv
      have h2 : LinearMap.det (L : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = frameDet x e z₀ := by
        rw [← det_chartFrameMap, ← hL]
        rfl
      rw [h2] at h1
      rw [eq_inv_of_mul_eq_one_left h1, abs_inv]
    have hμB : chartMeasure x U B = μHE[n + 1] (chartInv x '' B) := by
      rw [chartMeasure_apply x hU hB, inter_eq_left.2 hBO]
    have hνB : ν B = ∫⁻ z in B, ENNReal.ofReal |frameDet x e z|⁻¹ := by
      rw [hν, withDensity_apply _ hB, Measure.restrict_restrict hB, inter_eq_left.2 hBO]
    -- the inverse chart
    have h1 : μHE[n + 1] (chartInv x '' B) ≤ (τ : ℝ≥0∞) ^ (n + 1) * μHE[n + 1] (L.symm '' B) := by
      have hl : LipschitzOnWith τ (fun w => chartInv x (L w)) (L.symm '' B) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        simp only [L.apply_symm_apply]
        exact (hd a (hBN ha) b (hBN hb)).1
      have h := euclideanHausdorffMeasure_image_le (d := n + 1) hl
      rwa [image_image, image_congr fun z _ => by rw [L.apply_symm_apply]] at h
    -- the chart
    have h2 : μHE[n + 1] (L.symm '' B) ≤ (τ : ℝ≥0∞) ^ (n + 1) * μHE[n + 1] (chartInv x '' B) := by
      have hl : LipschitzOnWith τ (fun y => L.symm (extChartAt (𝓡∂ (n + 1)) x y)) (chartInv x '' B) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        simp only [chart_chartInv (hBO ha).1, chart_chartInv (hBO hb).1]
        exact (hd a (hBN ha) b (hBN hb)).2
      have h := euclideanHausdorffMeasure_image_le (d := n + 1) hl
      rwa [image_image, image_congr fun z hz => by rw [chart_chartInv (hBO hz).1]] at h
    -- the density
    have h3 : ν B ≤ τ * (D * volume B) := by
      rw [hνB, ← mul_assoc, ← setLIntegral_const]
      refine setLIntegral_mono' hB fun z hz => ?_
      rw [hD, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul τ.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hdens z (hBN hz)).1
    have h4 : D * volume B ≤ τ * ν B := by
      rw [hνB, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' hB fun z hz => ?_
      rw [hD, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul τ.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hdens z (hBN hz)).2
    rw [hμB]
    constructor
    · calc μHE[n + 1] (chartInv x '' B) ≤ (τ : ℝ≥0∞) ^ (n + 1) * (D * volume B) := himg ▸ h1
        _ ≤ (τ : ℝ≥0∞) ^ (n + 1) * (τ * ν B) := by gcongr
        _ = _ := by ring
    · calc ν B ≤ τ * (D * volume B) := h3
        _ ≤ τ * ((τ : ℝ≥0∞) ^ (n + 1) * μHE[n + 1] (chartInv x '' B)) :=
            mul_le_mul' le_rfl (by rw [← himg]; exact h2)
        _ = _ := by ring
  have hμO : ∀ B, MeasurableSet B → chartMeasure x U B = chartMeasure x U (B ∩ O) := fun B hB => by
    rw [chartMeasure_apply x hU hB, chartMeasure_apply x hU (hB.inter hOo.measurableSet), inter_assoc,
      inter_self]
  have hνO : ∀ B, MeasurableSet B → ν B = ν (B ∩ O) := fun B hB => by
    rw [hν, withDensity_apply _ hB, withDensity_apply _ (hB.inter hOo.measurableSet),
      Measure.restrict_restrict hB, Measure.restrict_restrict (hB.inter hOo.measurableSet), inter_assoc,
      inter_self]
  refine Measure.ext fun B hB => ?_
  rw [hμO B hB, hνO B hB]
  have hBO := hB.inter hOo.measurableSet
  refine le_antisymm (le_of_forall_pow_mul (n + 2) fun τ hτ => ?_)
    (le_of_forall_pow_mul (n + 2) fun τ hτ => ?_)
  · have h := measure_le_of_local (μ := chartMeasure x U) (ν := (τ : ℝ≥0∞) ^ (n + 2) • ν) (O := O)
      (fun z hz => by
        obtain ⟨N, h1, h2, h3⟩ := key τ hτ z hz
        exact ⟨N, h1, h2, fun B hB hBm => (h3 B hB hBm).1⟩) inter_subset_right hBO
    exact h
  · have h := measure_le_of_local (μ := ν) (ν := (τ : ℝ≥0∞) ^ (n + 2) • chartMeasure x U) (O := O)
      (fun z hz => by
        obtain ⟨N, h1, h2, h3⟩ := key τ hτ z hz
        exact ⟨N, h1, h2, fun B hB hBm => (h3 B hB hBm).2⟩) inter_subset_right hBO
    exact h

/-- **Integration in the chart.** -/
theorem integral_eq_chart (x : M) {U : Set M} (hU : IsOpen U) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y)
    {f : M → ℝ} (hf : Continuous f) (hf0 : ∀ y ∉ chartInv x '' frameDomain n x U, f y = 0) :
    ∫ y, f y ∂μHE[n + 1] = ∫ z in frameDomain n x U, |frameDet x e z|⁻¹ * f (chartInv x z) := by
  have hOo : IsOpen (frameDomain n x U) := isOpen_frameDomain x hU
  have hSm := (isOpen_image_frameDomain (n := n) x hU).measurableSet
  have hae : (volume.restrict (frameDomain n x U)).withDensity
      (fun z => ENNReal.ofReal |frameDet x e z|⁻¹) ≪ volume.restrict (frameDomain n x U) :=
    withDensity_absolutelyContinuous _ _
  have hcont : ContinuousOn (fun z => f (chartInv x z)) (frameDomain n x U) := by
    intro z hz
    have h1 : ContinuousAt (chartInv x) z := (contMDiffAt_chartInv hz.1).continuousAt
    exact (hf.continuousAt.comp h1).continuousWithinAt
  have hg : AEStronglyMeasurable (fun z : Euc (n + 1) => f (chartInv x z)) (chartMeasure (n := n) x U) := by
    rw [chartMeasure_eq x hU hesm heon]
    exact (hcont.aestronglyMeasurable hOo.measurableSet).mono_ac hae
  have hρ : AEMeasurable (fun z => ENNReal.ofReal |frameDet x e z|⁻¹) (volume.restrict (frameDomain n x U)) := by
    refine AEMeasurable.ennreal_ofReal (ContinuousOn.aemeasurable (fun z hz => ?_) hOo.measurableSet)
    exact (((continuousAt_frameDet hesm hz).abs).inv₀
      (abs_ne_zero.2 (frameDet_ne_zero hz.1 (heon _ hz.2)))).continuousWithinAt
  calc ∫ y, f y ∂μHE[n + 1] = ∫ y in chartInv x '' frameDomain n x U, f y ∂μHE[n + 1] :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hf0).symm
    _ = ∫ y in chartInv x '' frameDomain n x U, f (chartInv x (extChartAt (𝓡∂ (n + 1)) x y)) ∂μHE[n + 1] := by
        refine setIntegral_congr_fun hSm ?_
        rintro _ ⟨z, hz, rfl⟩
        beta_reduce
        rw [chart_chartInv hz.1]
    _ = ∫ z : Euc (n + 1), f (chartInv x z) ∂chartMeasure (n := n) x U :=
        (integral_map (aemeasurable_chart x hU) hg).symm
    _ = ∫ z in frameDomain n x U, |frameDet x e z|⁻¹ * f (chartInv x z) := by
        rw [chartMeasure_eq x hU hesm heon,
          integral_withDensity_eq_integral_toReal_smul₀ hρ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        beta_reduce
        rw [ENNReal.toReal_ofReal (inv_nonneg.2 (abs_nonneg _)), smul_eq_mul]

end Volume

end FreeBoundaryYau
