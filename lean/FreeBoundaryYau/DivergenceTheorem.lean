-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.ChartVolume
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The divergence theorem

On a Riemannian manifold with boundary the integral of the divergence of a smooth vector field with compact
support in the interior is zero.  The volume is the Hausdorff measure of the Riemannian distance.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module VectorField Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FreeBoundaryYau

/-- The integral of a directional derivative of a `C¹` function with compact support is zero. -/
theorem integral_fderiv_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : E) :
    ∫ z, fderiv ℝ g z v ∂μ = 0 := by
  have hcont : Continuous fun z => fderiv ℝ g z v := (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (fun z => fderiv ℝ g z v) μ :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  have hig : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := g)
    (v := v) (by simp) (by simpa using hi) (by simpa using hig) (fun z _ => differentiableAt_const _)
    (fun z _ => (hg.differentiable (by simp)) z)
  simpa using h

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

theorem contDiffAt_frameDet {x : M} {U : Set M} {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) {z : Euc (n + 1)} (hz : z ∈ frameDomain n x U) :
    ContDiffAt ℝ ∞ (frameDet x e) z := by
  let g : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => Euc (n + 1)) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det.toMultilinearMap, continuous_basis_det _⟩
  exact ContDiffAt.comp (g := g) z g.contDiff.contDiffAt
    (contDiffAt_pi.2 fun i => contDiffAt_pull hz.1 (hesm i _ hz.2))

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- The divergence theorem for a field with support in one chart. -/
theorem integral_divergence_of_chart (x : M) {U : Set M} (hU : IsOpen U) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y)
    {X : Field n M} (hX : FieldSmoothOn ∞ X univ) {K : Set M} (hK : IsCompact K)
    (hKO : K ⊆ chartInv x '' frameDomain n x U) (hX0 : ∀ y ∉ K, X y = 0) :
    ∫ y, divergence X y ∂μHE[n + 1] = 0 := by
  set O := frameDomain n x U with hO
  have hOo : IsOpen O := isOpen_frameDomain x hU
  have hdiv0 : ∀ y ∉ K, divergence X y = 0 := fun y hy =>
    divergence_eq_zero (by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with w hw using hX0 w hw)
  rw [integral_eq_chart x hU hesm heon (continuous_divergence hX) fun y hy => hdiv0 y fun h => hy (hKO h)]
  -- the support in the chart
  set K' := extChartAt (𝓡∂ (n + 1)) x '' K with hK'
  have hKs : K ⊆ (extChartAt (𝓡∂ (n + 1)) x).source := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hKO hy
    exact chartInv_mem_source hz.1
  have hK'c : IsCompact K' := hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hKs)
  have hK'O : K' ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKO hy
    rwa [chart_chartInv hz.1]
  have hpull0 : ∀ z ∈ O, z ∉ K' → pull x X z = 0 := by
    intro z hz hzK
    have h1 : X (chartInv x z) = 0 := hX0 _ fun h => hzK ⟨_, h, chart_chartInv hz.1⟩
    unfold pull
    rw [mpullback_apply, h1, map_zero]
    rfl
  let H : Fin (n + 1) → Euc (n + 1) → ℝ := fun k w => |frameDet x e w|⁻¹ * pull x X w k
  let G : Fin (n + 1) → Euc (n + 1) → ℝ := fun k => O.indicator (H k)
  have hG0 : ∀ k, ∀ z ∉ K', G k z = 0 := by
    intro k z hz
    by_cases hzO : z ∈ O
    · have h1 : G k z = H k z := indicator_of_mem hzO _
      rw [h1]
      simp only [H]
      rw [hpull0 z hzO hz]
      simp
    · exact indicator_of_notMem hzO _
  have hGH : ∀ k, ∀ z ∈ O, G k =ᶠ[𝓝 z] H k := fun k z hz => by
    filter_upwards [hOo.mem_nhds hz] with w hw using indicator_of_mem hw _
  have hGs : ∀ k, ContDiff ℝ 1 (G k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzO : z ∈ O
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hGH k z hzO)
      have h1 : ContDiffAt ℝ ∞ (fun w => |frameDet x e w|⁻¹) z :=
        ((contDiffAt_abs (frameDet_ne_zero hzO.1 (heon _ hzO.2))).comp z (contDiffAt_frameDet hesm hzO)).inv
          (abs_ne_zero.2 (frameDet_ne_zero hzO.1 (heon _ hzO.2)))
      have h2 : ContDiffAt ℝ ∞ (fun w => pull x X w k) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp z
          (contDiffAt_pull hzO.1 (hX.at_univ _))
      exact (h1.mul h2).of_le (by simp)
    · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℝ))) ?_
      filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds fun h => hzO (hK'O h)] with w hw using hG0 k w hw
  have hGc : ∀ k, HasCompactSupport (G k) := fun k => HasCompactSupport.intro hK'c (hG0 k)
  have hdG0 : ∀ k, ∀ z ∉ K', fderiv ℝ (G k) z = 0 := by
    intro k z hz
    have h1 : G k =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds hz] with w hw using hG0 k w hw
    rw [h1.fderiv_eq, fderiv_const_apply]
  calc ∫ z in O, |frameDet x e z|⁻¹ * divergence X (chartInv x z)
      = ∫ z in O, ∑ k, fderiv ℝ (G k) z (EuclideanSpace.single k 1) := by
        refine setIntegral_congr_fun hOo.measurableSet fun z hz => ?_
        beta_reduce
        rw [frameDet_mul_divergence hU hesm heon hz.1 hz.2 (hX.at_univ _)]
        exact Finset.sum_congr rfl fun k _ => by rw [(hGH k z hz).fderiv_eq]
    _ = ∫ z, ∑ k, fderiv ℝ (G k) z (EuclideanSpace.single k 1) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        exact Finset.sum_eq_zero fun k _ => by rw [hdG0 k z fun h => hz (hK'O h)]; rfl
    _ = ∑ k, ∫ z, fderiv ℝ (G k) z (EuclideanSpace.single k 1) := by
        refine integral_finsetSum _ fun k _ => ?_
        exact (((hGs k).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
          ((hGc k).fderiv_apply (𝕜 := ℝ) _)
    _ = 0 := Finset.sum_eq_zero fun k _ => integral_fderiv_apply_eq_zero (hGs k) (hGc k) _

theorem integrable_divergence {X : Field n M} (hX : FieldSmoothOn ∞ X univ) {K : Set M} (hK : IsCompact K)
    (hX0 : ∀ y ∉ K, X y = 0) : Integrable (divergence X) (μHE[n + 1] : Measure M) := by
  have := isFiniteMeasureOnCompacts_volume (n := n) (M := M)
  refine (continuous_divergence hX).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun y hy => ?_)
  exact divergence_eq_zero (by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with w hw using hX0 w hw)

/-- The divergence theorem for a field whose support is covered by finitely many sets where it is known. -/
theorem integral_divergence_of_cover {ι : Type*} {ρ : ι → M → ℝ}
    (hρ : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (ρ i))
    (hgood : ∀ i, ∀ X : Field n M, FieldSmoothOn ∞ X univ → ∀ K, IsCompact K → K ⊆ tsupport (ρ i) →
      (∀ y ∉ K, X y = 0) → ∫ y, divergence X y ∂μHE[n + 1] = 0) (t : Finset ι) :
    ∀ X : Field n M, FieldSmoothOn ∞ X univ → ∀ K, IsCompact K → (∀ y ∉ K, X y = 0) →
      (∀ y, X y ≠ 0 → ∃ i ∈ t, ρ i y = 1) → ∫ y, divergence X y ∂μHE[n + 1] = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro X hX K hK hX0 h
    have h1 : ∀ y, X y = 0 := fun y => by
      by_contra hy
      obtain ⟨i, hi, -⟩ := h y hy
      simp at hi
    have h2 : ∀ y, divergence X y = 0 := fun y => divergence_eq_zero (Eventually.of_forall h1)
    simp [h2]
  | insert i t hi ih =>
    intro X hX K hK hX0 h
    let Y : Field n M := fun y => ρ i y • X y
    let Z : Field n M := fun y => (1 - ρ i y) • X y
    have hY : FieldSmoothOn ∞ Y univ := fun y _ =>
      (FieldSmoothAt.smul (hρ i).contMDiffAt (hX.at_univ y)).contMDiffWithinAt
    have hZ : FieldSmoothOn ∞ Z univ := fun y _ =>
      (FieldSmoothAt.smul (contMDiffAt_const.sub (hρ i).contMDiffAt) (hX.at_univ y)).contMDiffWithinAt
    have hY0 : ∀ y ∉ K ∩ tsupport (ρ i), Y y = 0 := by
      intro y hy
      by_cases hyK : y ∈ K
      · have h1 : ρ i y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy ⟨hyK, h⟩
        simp only [Y, h1, zero_smul]
      · simp only [Y, hX0 y hyK, smul_zero]
    have hZ0 : ∀ y ∉ K, Z y = 0 := fun y hy => by simp only [Z, hX0 y hy, smul_zero]
    have hKi : IsCompact (K ∩ tsupport (ρ i)) := hK.inter_right (isClosed_tsupport _)
    have hsum : ∀ y, divergence X y = divergence Y y + divergence Z y := by
      intro y
      rw [← divergence_add hY hZ]
      congr 1
      funext w
      simp only [Y, Z, ← add_smul, add_sub_cancel, one_smul]
    have hYi := hgood i Y hY _ hKi inter_subset_right hY0
    have hZi := ih Z hZ K hK hZ0 fun y hy => by
      have h1 : X y ≠ 0 := fun h0 => hy (by simp only [Z, h0, smul_zero])
      have h2 : ρ i y ≠ 1 := fun h0 => hy (by simp only [Z, h0, sub_self, zero_smul])
      obtain ⟨j, hj, hj1⟩ := h y h1
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hj1 h2
      · exact ⟨j, hj, hj1⟩
    simp only [hsum]
    rw [integral_add (integrable_divergence hY hKi hY0) (integrable_divergence hZ hK hZ0), hYi, hZi, add_zero]

/-- **The divergence theorem** for smooth fields with compact support in the interior. -/
theorem integral_divergence_eq_zero {X : Field n M} (hX : FieldSmoothOn ∞ X univ) {K : Set M}
    (hK : IsCompact K) (hKi : ∀ y ∈ K, y ∉ (𝓡∂ (n + 1)).boundary M) (hX0 : ∀ y ∉ K, X y = 0) :
    ∫ y, divergence X y ∂μHE[n + 1] = 0 := by
  -- a bump function with support in a chart with a frame, near each point of `K`
  have hbump : ∀ y : K, ∃ f : SmoothBumpFunction (𝓡∂ (n + 1)) (y : M),
      ∀ Y : Field n M, FieldSmoothOn ∞ Y univ → ∀ C, IsCompact C → C ⊆ tsupport f →
        (∀ w ∉ C, Y w = 0) → ∫ w, divergence Y w ∂μHE[n + 1] = 0 := by
    rintro ⟨y, hy⟩
    obtain ⟨U, e, hU, hyU, hesm, heon⟩ := exists_orthonormal_frame (n := n) y
    have hint : (𝓡∂ (n + 1)).IsInteriorPoint y := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact hKi y hy
    have hyO : y ∈ chartInv y '' frameDomain n y U := by
      refine ⟨extChartAt (𝓡∂ (n + 1)) y y, ⟨⟨mem_extChartAt_target y, hint⟩, ?_⟩, extChartAt_to_inv y⟩
      change (extChartAt (𝓡∂ (n + 1)) y).symm (extChartAt (𝓡∂ (n + 1)) y y) ∈ U
      rwa [extChartAt_to_inv]
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ (n + 1)) y).mem_iff.1
      ((isOpen_image_frameDomain y hU).mem_nhds hyO)
    exact ⟨f, fun Y hY C hC hCf hY0 => integral_divergence_of_chart y hU hesm heon hY hC (hCf.trans hf) hY0⟩
  choose f hf using hbump
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => {w | f ⟨y, hy⟩ w = 1})
    fun y hy => (f ⟨y, hy⟩).eventuallyEq_one
  refine integral_divergence_of_cover (ρ := fun y => f y) (fun y => (f y).contMDiff) hf t X hX K hK hX0
    fun y hy => ?_
  have hyK : y ∈ K := by
    by_contra h
    exact hy (hX0 y h)
  obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 (ht hyK)
  exact ⟨i, hi, hiy⟩

theorem IsTestField.integral_divergence {U : Set M} {X : Field n M} (h : IsTestField U X) :
    ∫ y, divergence X y ∂μHE[n + 1] = 0 := by
  obtain ⟨hX, ⟨C, hCU, hC, hC0⟩, -⟩ := h
  exact integral_divergence_eq_zero hX hC (fun y hy => (hCU hy).2) hC0

/-- The perimeter of the complement of a measurable set in `U` is at most the perimeter of the set. -/
theorem perimeter_le_of_compl {E F U : Set M} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hU : MeasurableSet U) (hEF : (F ∩ U : Set M) =ᵐ[μHE[n + 1]] (U \ E : Set M)) :
    perimeter n F U ≤ perimeter n E U := by
  have := isFiniteMeasureOnCompacts_volume (n := n) (M := M)
  exact perimeter_le_of_compl_of_divergence hE hF hU (fun X hX => hX.integral_divergence) hEF

end FreeBoundaryYau
