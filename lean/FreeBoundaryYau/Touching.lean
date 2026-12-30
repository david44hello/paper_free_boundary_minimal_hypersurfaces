-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Maximum
public import FreeBoundaryYau.Hessian
public import FreeBoundaryYau.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The contradiction at a strictly mean convex contact point
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

theorem reg_subset (S : Set M) : reg n S ⊆ S := by
  rintro z (hz | hz)
  exacts [hz.1, hz.1]

theorem reg_eq_diff (S : Set M) : reg n S = S \ sing n S := by
  ext z
  constructor
  · exact fun hz => ⟨reg_subset S hz, fun h => h.2 hz⟩
  · rintro ⟨hzS, hz⟩
    by_contra h
    exact hz ⟨hzS, h⟩

theorem fieldSmoothAt_zero (k : ℕ∞ω) {X : Field n M} {y : M} (h : ∀ᶠ z in 𝓝 y, X z = 0) :
    FieldSmoothAt k X y := by
  have h0 : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc (n + 1))) k
      (fun z => (⟨z, (0 : TangentSpace (𝓡∂ (n + 1)) z)⟩ : TangentBundle (𝓡∂ (n + 1)) M)) y :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (n + 1)) : M → Type _)).contMDiffAt
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [h] with z hz
  rw [hz]

theorem divAlong_eq_zero {X : Field n M} {y : M} (h : ∀ᶠ z in 𝓝 y, X z = 0)
    (Q : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) y)) : divAlong X y Q = 0 := by
  unfold divAlong
  exact Finset.sum_eq_zero fun i _ => by rw [nabla_eq_zero h, inner_zero_left]

theorem nabla_add_const_smul {Z Q : Field n M} {y : M} (ε : ℝ) (hZ : FieldSmoothAt ∞ Z y)
    (hQ : FieldSmoothAt ∞ Q y) (v : TangentSpace (𝓡∂ (n + 1)) y) :
    nabla (fun z => Z z + ε • Q z) y v = nabla Z y v + ε • nabla Q y v := by
  have h1 : FieldSmoothAt ∞ (fun z => ε • Q z) y :=
    FieldSmoothAt.smul (f := fun _ => ε) contMDiffAt_const hQ
  rw [nabla_add hZ h1, nabla_smul (f := fun _ => ε) contMDiffAt_const hQ, mvfderiv_const]
  simp

variable [MeasurableSpace M] [BorelSpace M]

/-- **The integral part of the contact argument.**  Let `h ≥ 0` have compact support in the open set
`V`, where all regular points of `S` are interior ones.  If the divergence of `h Z` along `S` is at
most `-c h` and `h` is positive somewhere on `S`, then the integral of this divergence is
negative. -/
theorem integral_divAlong_neg {S V C : Set M} (hS : IsClosed S) (hfin : μHE[n] S < ⊤)
    (hsing : μHE[n] (sing n S) = 0) (hV : IsOpen V)
    (hregV : ∀ y ∈ reg n S, y ∈ V → y ∈ regInterior n S) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y)
    {h : M → ℝ} {Z : Field n M} (hC : IsCompact C) (hCV : C ⊆ V)
    (hoff : ∀ y ∉ C, ∀ᶠ z in 𝓝 y, h z = 0)
    (hhsm : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ h y) (hZsm : ∀ y ∈ V, FieldSmoothAt ∞ Z y)
    (hh0 : ∀ y, 0 ≤ h y) {c : ℝ} (hc : 0 < c)
    (hpoint : ∀ y ∈ reg n S, divAlong (fun z => h z • Z z) y (tangentPlane n S y) ≤ -c * h y)
    {y₀ : M} (hy₀ : 0 < h y₀) (hsupp : ∀ V, IsOpen V → y₀ ∈ V → 0 < μHE[n] (S ∩ V)) :
    ∫ y in reg n S, divAlong (fun z => h z • Z z) y (tangentPlane n S y) ∂μHE[n] < 0 := by
  set X : Field n M := fun y => h y • Z y with hX
  have hXoff : ∀ y ∉ C, ∀ᶠ z in 𝓝 y, X z = 0 := fun y hy =>
    (hoff y hy).mono fun z hz => by simp only [hX, hz, zero_smul]
  have hXsm : ∀ y, FieldSmoothAt ∞ X y := by
    intro y
    by_cases hy : y ∈ C
    · exact FieldSmoothAt.smul (hhsm y (hCV hy)) (hZsm y (hCV hy))
    · exact fieldSmoothAt_zero _ (hXoff y hy)
  have hhcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ C
    · exact (hhsm y (hCV hy)).continuousAt
    · exact continuousAt_const.congr ((hoff y hy).mono fun z hz => hz.symm)
  -- integrability along the regular part
  have hregm : MeasurableSet (reg n S) := by
    rw [reg_eq_diff]
    exact hS.measurableSet.diff (isClosed_sing n hS).measurableSet
  have hregfin : μHE[n] (reg n S) ≠ ⊤ := ((measure_mono (reg_subset S)).trans_lt hfin).ne
  have hcontdiv : ContinuousOn (fun y => divAlong X y (tangentPlane n S y)) (reg n S) := by
    intro y hy
    by_cases hyf : y ∈ C
    · exact continuousWithinAt_divAlong hV (fun z _ => hXsm z)
        (fun z hz => hregV z hz.2 hz.1.2) hy (hCV hyf)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hyf] with z hz
      exact (divAlong_eq_zero (hXoff z hz) _).symm
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ reg n S, ‖divAlong X y (tangentPlane n S y)‖ ≤ R := by
    have h1 : ContinuousOn (fun y => 2 * ∑ i, ∑ j, |inner ℝ (nabla X y (e i y)) (e j y)|)
        C := fun y hy => by
      refine ContinuousAt.continuousWithinAt (continuousAt_const.mul
        (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_))
      exact (contMDiffAt_nabla_inner hV (hesm i) (hesm j) (fun z _ => hXsm z)
        (hCV hy)).continuousAt.abs
    obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn h1
    refine ⟨max R 0, fun y hy => ?_⟩
    by_cases hyf : y ∈ C
    · refine le_max_of_le_left (le_trans ?_ (hR y hyf))
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_divAlong_le (hregV y hy (hCV hyf)) (heon y (hCV hyf))).trans (le_abs_self _)
    · rw [divAlong_eq_zero (hXoff y hyf), norm_zero]
      exact le_max_right _ _
  have : IsFiniteMeasure (μHE[n].restrict (reg n S)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hregfin.lt_top⟩
  have hint : IntegrableOn (fun y => divAlong X y (tangentPlane n S y)) (reg n S) μHE[n] :=
    Integrable.of_bound (hcontdiv.aestronglyMeasurable hregm) R ((ae_restrict_mem hregm).mono hR)
  obtain ⟨R', hR'⟩ := hC.exists_bound_of_continuousOn hhcont.continuousOn
  have hinth : IntegrableOn h (reg n S) μHE[n] := by
    refine Integrable.of_bound hhcont.aestronglyMeasurable (max R' 0)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · exact le_max_of_le_left (hR' y hy)
    · rw [(hoff y hy).self_of_nhds, norm_zero]
      exact le_max_right _ _
  -- the integral of `h` is positive
  have hhpos : 0 < ∫ y in reg n S, h y ∂μHE[n] := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hh0) hinth]
    have hpos := hsupp _ (isOpen_lt continuous_const hhcont) hy₀
    refine lt_of_lt_of_le hpos ?_
    calc μHE[n] (S ∩ {y | 0 < h y})
        ≤ μHE[n] ((Function.support h ∩ reg n S) ∪ sing n S) := by
          refine measure_mono fun y hy => ?_
          by_cases hys : y ∈ sing n S
          · exact Or.inr hys
          · refine Or.inl ⟨(ne_of_gt hy.2 : h y ≠ 0), ?_⟩
            rw [reg_eq_diff]
            exact ⟨hy.1, hys⟩
      _ ≤ _ := measure_union_le _ _
      _ = μHE[n] (Function.support h ∩ reg n S) := by rw [hsing, add_zero]
  have hle : ∫ y in reg n S, divAlong X y (tangentPlane n S y) ∂μHE[n] ≤
      ∫ y in reg n S, -c * h y ∂μHE[n] :=
    setIntegral_mono_on hint (hinth.const_mul _) hregm hpoint
  refine hle.trans_lt ?_
  rw [integral_const_mul]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hc) hhpos

theorem divAlong_smul_eq_zero {h : M → ℝ} {Z : Field n M} {y : M}
    (hh : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ h y) (hZ : FieldSmoothAt ∞ Z y) (h0 : h y = 0)
    (hd : ∀ v, mvfderiv (𝓡∂ (n + 1)) h y v = 0)
    (Q : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) y)) :
    divAlong (fun z => h z • Z z) y Q = 0 := by
  unfold divAlong
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [nabla_smul hh hZ, h0, hd, zero_smul, zero_smul, add_zero, inner_zero_left]

/-- **The test field.**  Let `wt` be a function on the open set `V` for which the trace of the
Hessian over all hyperplanes is at most `-c + C |∇^T wt|²` at the points of `S` where `0 ≤ wt < s`.
If `wt < s` at a point of `S` and `wt ≥ s` on `S` away from it, then a smooth field with compact
support in `V` that vanishes where `wt > s` has negative total divergence along `S`. -/
theorem exists_field_integral_neg {S V : Set M} (hS : IsClosed S) (hfin : μHE[n] S < ⊤)
    (hsing : μHE[n] (sing n S) = 0) (hV : IsOpen V)
    (hregV : ∀ y ∈ reg n S, y ∈ V → y ∈ regInterior n S) {e : Fin (n + 1) → Field n M}
    (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y)
    {wt f : M → ℝ} (hwt : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ wt y)
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f) (hf0 : ∀ y, 0 ≤ f y) (hfc : HasCompactSupport f)
    (hfV : tsupport f ⊆ V) {O : Set M} (hO : IsOpen O) (hO1 : ∀ y ∈ O, f y = 1) {c C s : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hs : s ≤ 1 / (C + 1))
    (hfar : ∀ y ∈ S, y ∈ tsupport f → y ∉ O → s ≤ wt y)
    (hnear : ∀ y ∈ S, y ∈ V → wt y < s → 0 ≤ wt y ∧ ∀ ν : Fin (n + 1) → ℝ, ∑ i, ν i ^ 2 = 1 →
      hypTrace ν (fun i j => hess e wt y (e i y) (e j y)) ≤
        -c + C * hypSq ν fun i => mvfderiv (𝓡∂ (n + 1)) wt y (e i y))
    {y₀ : M} (hy₀ : y₀ ∈ O) (hy₀s : wt y₀ < s)
    (hsupp : ∀ V, IsOpen V → y₀ ∈ V → 0 < μHE[n] (S ∩ V)) :
    ∃ X : Field n M, (∀ y, FieldSmoothAt ∞ X y) ∧ (∀ y ∉ tsupport f, ∀ᶠ z in 𝓝 y, X z = 0) ∧
      (∀ y ∈ V, s < wt y → ∀ᶠ z in 𝓝 y, X z = 0) ∧
      ∫ y in reg n S, divAlong X y (tangentPlane n S y) ∂μHE[n] < 0 := by
  set Z : Field n M := gradField e wt with hZ
  have hZsm : ∀ y ∈ V, FieldSmoothAt ∞ Z y := fun y hy =>
    fieldSmoothAt_gradField (fun i => hesm i y hy) (hwt y hy)
  set h : M → ℝ := fun y => f y * expNegInvGlue (s - wt y) with hh
  have hψsm : ContDiff ℝ ∞ fun t : ℝ => expNegInvGlue (s - t) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hgsm : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => expNegInvGlue (s - wt z)) y :=
    fun y hy => ContMDiffAt.comp (g := fun t : ℝ => expNegInvGlue (s - t)) y
      hψsm.contMDiff.contMDiffAt (hwt y hy)
  have hhsm : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ h y := fun y hy =>
    (hf y).mul (hgsm y hy)
  have hh0 : ∀ y, 0 ≤ h y := fun y => mul_nonneg (hf0 y) (expNegInvGlue.nonneg _)
  have hoff : ∀ y ∉ tsupport f, ∀ᶠ z in 𝓝 y, h z = 0 := by
    intro y hy
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
    simp only [hh, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hoff' : ∀ y ∈ V, s < wt y → ∀ᶠ z in 𝓝 y, h z = 0 := by
    intro y hy hlt
    filter_upwards [(hwt y hy).continuousAt.eventually (eventually_gt_nhds hlt)] with z hz
    simp only [hh, expNegInvGlue.zero_of_nonpos (by linarith : s - wt z ≤ 0), mul_zero]
  -- the test field
  set X : Field n M := fun y => h y • Z y with hX
  have hXoff : ∀ y ∉ tsupport f, ∀ᶠ z in 𝓝 y, X z = 0 := fun y hy =>
    (hoff y hy).mono fun z hz => by simp only [hX, hz, zero_smul]
  have hXsm : ∀ y, FieldSmoothAt ∞ X y := by
    intro y
    by_cases hy : y ∈ tsupport f
    · exact FieldSmoothAt.smul (hhsm y (hfV hy)) (hZsm y (hfV hy))
    · exact fieldSmoothAt_zero _ (hXoff y hy)
  -- the pointwise inequality
  have hpoint : ∀ y ∈ reg n S, divAlong X y (tangentPlane n S y) ≤ -c * h y := by
    intro y hy
    by_cases hyf : y ∈ tsupport f
    swap
    · rw [divAlong_eq_zero (hXoff y hyf), (hoff y hyf).self_of_nhds, mul_zero]
    have hyV := hfV hyf
    have hyS : y ∈ S := reg_subset S hy
    have hdg : ∀ v, mvfderiv (𝓡∂ (n + 1)) (fun z => expNegInvGlue (s - wt z)) y v =
        -deriv expNegInvGlue (s - wt y) * inner ℝ (Z y) v := by
      intro v
      rw [mvfderiv_comp_real (g := fun t : ℝ => expNegInvGlue (s - t))
        (hψsm.differentiable (by simp) _) ((hwt y hyV).mdifferentiableAt (by simp)),
        deriv_comp_const_sub, hZ, inner_gradField (heon y hyV)]
    have hdh : ∀ v, mvfderiv (𝓡∂ (n + 1)) h y v =
        f y * (-deriv expNegInvGlue (s - wt y) * inner ℝ (Z y) v)
          + expNegInvGlue (s - wt y) * mvfderiv (𝓡∂ (n + 1)) f y v := by
      intro v
      rw [hh, mvfderiv_fun_mul ((hf y).mdifferentiableAt (by simp))
        ((hgsm y hyV).mdifferentiableAt (by simp)), ← hdg v]
      rfl
    rcases le_or_gt s (wt y) with hle | hlt
    · have hτ : s - wt y ≤ 0 := by linarith
      have h0 : h y = 0 := by simp only [hh, expNegInvGlue.zero_of_nonpos hτ, mul_zero]
      rw [h0, mul_zero, hX, divAlong_smul_eq_zero (hhsm y hyV) (hZsm y hyV) h0 fun v => ?_]
      rw [hdh, deriv_expNegInvGlue_of_nonpos hτ, expNegInvGlue.zero_of_nonpos hτ]
      ring
    · have hτ : 0 < s - wt y := by linarith
      obtain ⟨hwt0, hb⟩ := hnear y hyS hyV hlt
      have hyO : y ∈ O := by
        by_contra hyO
        exact absurd (hfar y hyS hyf hyO) (not_le.2 hlt)
      have hf1 : f y = 1 := hO1 y hyO
      have hdf : ∀ v, mvfderiv (𝓡∂ (n + 1)) f y v = 0 := by
        intro v
        have h1 : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ) (f : M → ℝ) y
            (0 : TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] TangentSpace 𝓘(ℝ) (f y)) := by
          have h2 := (hasMFDerivAt_const (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ)) (1 : ℝ) y)
          refine h2.congr_of_eventuallyEq ?_
          filter_upwards [hO.mem_nhds hyO] with z hz using hO1 z hz
        simp [mvfderiv, h1.mfderiv]
      have hbound : ∀ ν : Fin (n + 1) → ℝ, ∑ i, ν i ^ 2 = 1 →
          ∑ i, inner ℝ (nabla Z y (e i y)) (e i y)
            - ∑ i, ∑ j, ν i * ν j * inner ℝ (nabla Z y (e i y)) (e j y) ≤
            -c + C * (∑ i, inner ℝ (Z y) (e i y) ^ 2 - (∑ i, inner ℝ (Z y) (e i y) * ν i) ^ 2) := by
        intro ν hν
        simp only [hZ, inner_gradField (heon y hyV)]
        exact hb ν hν
      refine divAlong_le (hregV y hy hyV) (heon y hyV) (hhsm y hyV) (hZsm y hyV)
        (κ := -deriv expNegInvGlue (s - wt y)) (hh0 y) (fun v => ?_) ?_ hbound
      · rw [hdh, hdf, hf1]
        ring
      · rw [deriv_expNegInvGlue_of_pos hτ]
        simp only [hh, hf1, one_mul]
        have hτs : s - wt y ≤ 1 / (C + 1) := by linarith
        have hC1 : 0 < C + 1 := by linarith
        have h1 : C ≤ ((s - wt y) ^ 2)⁻¹ := by
          have h3 : C + 1 ≤ (s - wt y)⁻¹ := by
            rw [le_inv_comm₀ hC1 hτ, ← one_div]
            exact hτs
          have h4 : ((s - wt y) ^ 2)⁻¹ = (s - wt y)⁻¹ * (s - wt y)⁻¹ := by rw [sq, mul_inv]
          rw [h4]
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (expNegInvGlue.nonneg (s - wt y))
        linarith
  refine ⟨X, hXsm, hXoff, fun y hy hlt => (hoff' y hy hlt).mono fun z hz => by
    simp only [hX, hz, zero_smul], ?_⟩
  refine integral_divAlong_neg (V := V) (C := tsupport f) hS hfin hsing hV hregV hesm heon hfc hfV
    hoff hhsm hZsm hh0 hc hpoint (y₀ := y₀) ?_ hsupp
  simp only [hh, hO1 y₀ hy₀, one_mul]
  exact expNegInvGlue.pos_of_pos (by linarith)

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The strict function at a contact point.**  Let `w` be smooth near `x` with gradient `Z ≠ 0` at
`x` and with a negative trace of `∇ Z` over the hyperplane orthogonal to `Z x`.  After adding a small
multiple of the squared distance in the chart the trace of the Hessian satisfies the estimate that
`exists_field_integral_neg` needs. -/
theorem exists_strict_function {U : Set M} {x : M} (hU : IsOpen U) (hxU : x ∈ U) {w : M → ℝ}
    {Z : Field n M} (hw : ∀ y ∈ U, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w y)
    (hZ : ∀ y ∈ U, FieldSmoothAt ∞ Z y)
    (hgrad : ∀ y ∈ U, ∀ v, inner ℝ (Z y) v = mvfderiv (𝓡∂ (n + 1)) w y v) (hZ0 : Z x ≠ 0)
    (hneg : ‖Z x‖ ^ 2 * divAlong Z x ⊤ - inner ℝ (nabla Z x (Z x)) (Z x) < 0) :
    ∃ (V : Set M) (e : Fin (n + 1) → Field n M) (ε c C : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      V ⊆ (extChartAt (𝓡∂ (n + 1)) x).source ∧ (∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) ∧
      (∀ y ∈ V, Orthonormal ℝ fun i => e i y) ∧ 0 < ε ∧ 0 < c ∧ 0 ≤ C ∧
      (∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
        (fun z => w z - w x + ε * chartSq (n := n) x z) y) ∧
      ∀ y ∈ V, ∀ ν : Fin (n + 1) → ℝ, ∑ i, ν i ^ 2 = 1 →
        hypTrace ν (fun i j => hess e (fun z => w z - w x + ε * chartSq (n := n) x z) y
          (e i y) (e j y)) ≤
        -c + C * hypSq ν fun i =>
          mvfderiv (𝓡∂ (n + 1)) (fun z => w z - w x + ε * chartSq (n := n) x z) y (e i y) := by
  classical
  obtain ⟨U₀, e, hU₀, hxU₀, hesm, heon⟩ := exists_orthonormal_frame (n := n) x
  set q : M → ℝ := chartSq (n := n) x with hq
  set Q : Field n M := gradField e q with hQ
  set V₀ : Set M := U ∩ U₀ ∩ (extChartAt (𝓡∂ (n + 1)) x).source with hV₀def
  have hV₀ : IsOpen V₀ := (hU.inter hU₀).inter (isOpen_extChartAt_source x)
  have hxV₀ : x ∈ V₀ := ⟨⟨hxU, hxU₀⟩, mem_extChartAt_source x⟩
  have hqsm : ∀ y ∈ V₀, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ q y := fun y hy =>
    contMDiffAt_chartSq hy.2
  have hesm' : ∀ i, ∀ y ∈ V₀, FieldSmoothAt ∞ (e i) y := fun i y hy => hesm i y hy.1.2
  have hQsm : ∀ y ∈ V₀, FieldSmoothAt ∞ Q y := fun y hy =>
    fieldSmoothAt_gradField (fun i => hesm' i y hy) (hqsm y hy)
  have hQx : Q x = 0 := by
    simp only [hQ, gradField, hq, mvfderiv_chartSq_self, zero_smul, Finset.sum_const_zero]
  -- a small multiple of `q` makes the minimum strict and keeps the trace negative
  set A := ‖Z x‖ ^ 2 * divAlong Z x ⊤ - inner ℝ (nabla Z x (Z x)) (Z x) with hA
  set B := ‖Z x‖ ^ 2 * divAlong Q x ⊤ - inner ℝ (nabla Q x (Z x)) (Z x) with hB
  obtain ⟨ε, hε, hεneg⟩ : ∃ ε : ℝ, 0 < ε ∧ A + ε * B < 0 := by
    refine ⟨-A / (2 * (|B| + 1)), by have := abs_nonneg B; positivity [neg_pos.2 hneg], ?_⟩
    have hB1 : 0 < |B| + 1 := by positivity
    have h1 : -A / (2 * (|B| + 1)) * B ≤ -A / (2 * (|B| + 1)) * (|B| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self B).trans (by linarith))
        (div_nonneg (by linarith) (by positivity))
    have h2 : -A / (2 * (|B| + 1)) * (|B| + 1) = -A / 2 := by field_simp
    linarith
  set Zε : Field n M := fun y => Z y + ε • Q y with hZε
  have hZεsm : ∀ y ∈ V₀, FieldSmoothAt ∞ Zε y := fun y hy =>
    ContMDiffAt.add_section (hZ y hy.1.1)
      (FieldSmoothAt.smul (f := fun _ => ε) contMDiffAt_const (hQsm y hy))
  have hZεx : Zε x = Z x := by simp [hZε, hQx]
  set wt : M → ℝ := fun y => w y - w x + ε * q y with hwt
  have hwtsm : ∀ y ∈ V₀, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ wt y := by
    intro y hy
    have h1 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ε • q z) y :=
      ContMDiffAt.comp (g := fun t : ℝ => ε • t) y
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ε • t).contMDiff.contMDiffAt (hqsm y hy)
    exact ((hw y hy.1.1).sub contMDiffAt_const).add h1
  -- the derivative of `wt`
  have hdwt : ∀ y ∈ V₀, ∀ v, mvfderiv (𝓡∂ (n + 1)) wt y v = inner ℝ (Zε y) v := by
    intro y hy v
    have h1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) w y := (hw y hy.1.1).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) q y := (hqsm y hy).mdifferentiableAt (by simp)
    have h3 : mvfderiv (𝓡∂ (n + 1)) wt y =
        mvfderiv (𝓡∂ (n + 1)) w y + ε • mvfderiv (𝓡∂ (n + 1)) q y := by
      have h4 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z => w z - w x) y :=
        h1.sub mdifferentiableAt_const
      have h5 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z => ε • q z) y := h2.const_smul ε
      have h6 : wt = fun y => w y - w x + ε • q y := rfl
      rw [h6, mvfderiv_fun_add h4 h5, mvfderiv_fun_sub h1 mdifferentiableAt_const, mvfderiv_const,
        sub_zero, mvfderiv_fun_const_smul]
    rw [h3, hZε, inner_add_left, inner_smul_left, hgrad y hy.1.1, inner_gradField (heon y hy.1.2)]
    rfl
  have hfield : ∀ y ∈ V₀, Zε y = gradField e wt y := fun y hy =>
    ext_inner_right ℝ fun v => by rw [← hdwt y hy, inner_gradField (heon y hy.1.2)]
  have hhess : ∀ v w', hess e wt x v w' = inner ℝ (nabla Zε x v) w' := fun v w' => by
    rw [hess, nabla_congr (hZεsm x hxV₀) (by
      filter_upwards [hV₀.mem_nhds hxV₀] with y hy using hfield y hy) v]
  have hnabla : ∀ v, nabla Zε x v = nabla Z x v + ε • nabla Q x v :=
    nabla_add_const_smul ε (hZ x hxU) (hQsm x hxV₀)
  have hex := heon x hxU₀
  have hsq : ∀ v : TangentSpace (𝓡∂ (n + 1)) x, ∑ i, inner ℝ v (e i x) ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have h1 := (frameBasis hex).sum_sq_norm_inner_left v
    simpa [frameBasis_apply, sq_abs] using h1
  have hgsm : ∀ y ∈ V₀, FieldSmoothAt ∞ (gradField e wt) y := fun y hy =>
    fieldSmoothAt_gradField (fun i => hesm' i y hy) (hwtsm y hy)
  have hzx : ∀ i, mvfderiv (𝓡∂ (n + 1)) wt x (e i x) = inner ℝ (Z x) (e i x) := fun i => by
    rw [hdwt x hxV₀, hZεx]
  obtain ⟨c, C, hc, hC, hev⟩ := exists_trace_bound (x := x)
    (a := fun y i j => hess e wt y (e i y) (e j y))
    (z := fun y i => mvfderiv (𝓡∂ (n + 1)) wt y (e i y))
    (fun i j => (contMDiffAt_nabla_inner hV₀ (hesm' i) (hesm' j) hgsm hxV₀).continuousAt)
    (fun i => (ContMDiffAt.mvfderiv (hwtsm x hxV₀) (hesm' i x hxV₀) (m := ∞) (by simp)).continuousAt)
    (by
      intro h0
      have h1 : ‖Z x‖ ^ 2 = 0 := by
        rw [← hsq]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h2 := congrFun h0 i
        simp only [hzx, Pi.zero_apply] at h2
        rw [h2]
        simp
      exact hZ0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)))
    (by
      simp only [hzx, hhess]
      have h1 : ∑ i, inner ℝ (Z x) (e i x) ^ 2 = ‖Z x‖ ^ 2 := hsq _
      have h2 : ∑ i, inner ℝ (nabla Zε x (e i x)) (e i x)
          = divAlong Z x ⊤ + ε * divAlong Q x ⊤ := by
        rw [divAlong_top hex, divAlong_top hex, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hnabla, inner_add_left, inner_smul_left]
        rfl
      have h3 : ∑ i, ∑ j, inner ℝ (Z x) (e i x) * inner ℝ (Z x) (e j x) *
          inner ℝ (nabla Zε x (e i x)) (e j x) =
          inner ℝ (nabla Z x (Z x)) (Z x) + ε * inner ℝ (nabla Q x (Z x)) (Z x) := by
        have h4 := inner_map_self_eq_sum (nablaL Zε x) (frameBasis hex) (Z x)
        simp only [frameBasis_apply, nablaL_apply] at h4
        rw [hnabla, inner_add_left, inner_smul_left] at h4
        refine Eq.trans ?_ h4.symm
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [real_inner_comm (Z x) (e i x), real_inner_comm (Z x) (e j x)]
      rw [h1, h2, h3]
      calc _ = A + ε * B := by rw [hA, hB]; ring
        _ < 0 := hεneg)
  obtain ⟨V₁, hV₁, hV₁o, hxV₁⟩ := eventually_nhds_iff.1 hev
  exact ⟨V₁ ∩ V₀, e, ε, c, C, hV₁o.inter hV₀, ⟨hxV₁, hxV₀⟩, fun y hy => hy.2.1.1, fun y hy => hy.2.2,
    fun i y hy => hesm' i y hy.2, fun y hy => heon y hy.2.1.2, hε, hc, hC,
    fun y hy => hwtsm y hy.2, fun y hy ν hν => hV₁ y hy.1 ν hν⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [NeZero n] [MeasurableSpace M] [BorelSpace M] in
/-- A smooth bump function at `x` with support in a given neighborhood, and a positive lower bound of
the squared distance in the chart where it is not one. -/
theorem exists_bump [IsManifold (𝓡∂ (n + 1)) ∞ M] {V : Set M} {x : M} (hV : IsOpen V) (hxV : x ∈ V)
    (hVsrc : V ⊆ (extChartAt (𝓡∂ (n + 1)) x).source) :
    ∃ (f : M → ℝ) (O : Set M) (m : ℝ), ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f ∧ (∀ y, 0 ≤ f y) ∧
      HasCompactSupport f ∧ tsupport f ⊆ V ∧ IsOpen O ∧ x ∈ O ∧ (∀ y ∈ O, f y = 1) ∧ 0 < m ∧
      ∀ y ∈ tsupport f, y ∉ O → m ≤ chartSq (n := n) x y := by
  obtain ⟨f, -, hfV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ (n + 1)) x).mem_iff.1
    (hV.mem_nhds hxV)
  obtain ⟨O, hO1, hO, hxO⟩ := eventually_nhds_iff.1 f.eventuallyEq_one
  obtain ⟨m, hm, hmK⟩ : ∃ m, 0 < m ∧ ∀ y ∈ tsupport f \ O, m ≤ chartSq (n := n) x y := by
    refine (IsCompact.diff f.hasCompactSupport hO).exists_forall_le' (f := chartSq (n := n) x)
      (a := 0) ?_ ?_
    · exact fun y hy => (contMDiffAt_chartSq (hVsrc (hfV hy.1))).continuousAt.continuousWithinAt
    · exact fun y hy => chartSq_pos (hVsrc (hfV hy.1)) fun h => hy.2 (h ▸ hxO)
  exact ⟨f, O, m, f.contMDiff, fun y => f.nonneg, f.hasCompactSupport, hfV, hO, hxO, hO1, hm,
    fun y hy hyO => hmK y ⟨hy, hyO⟩⟩

/-- **The contact argument.**  Let `S` be closed with finite area and with a singular set of area zero,
and let `x` be in the support of its area.  Let `S` be stationary for all fields with compact support in `W`,
and let all regular points in `W` be interior ones.  Let `w` be a smooth function on an open set `U ⊆ W`
around `x` with gradient `Z ≠ 0` at `x`, and `w ≥ w x` on `S ∩ U`.  Then the trace of `∇ Z` over the
hyperplane orthogonal to `Z x` is not negative. -/
theorem not_touching {S W U : Set M} {x : M} (hS : IsClosed S) (hfin : μHE[n] S < ⊤)
    (hsupp : ∀ V, IsOpen V → x ∈ V → 0 < μHE[n] (S ∩ V)) (hsing : μHE[n] (sing n S) = 0)
    (hst : IsStationaryIn n S W) (hreg : reg n S ∩ W ⊆ regInterior n S) (hU : IsOpen U)
    (hxU : x ∈ U) (hUW : U ⊆ W) {w : M → ℝ} {Z : Field n M}
    (hw : ∀ y ∈ U, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w y) (hZ : ∀ y ∈ U, FieldSmoothAt ∞ Z y)
    (hgrad : ∀ y ∈ U, ∀ v, inner ℝ (Z y) v = mvfderiv (𝓡∂ (n + 1)) w y v) (hZ0 : Z x ≠ 0)
    (hside : ∀ y ∈ S ∩ U, w x ≤ w y)
    (hneg : ‖Z x‖ ^ 2 * divAlong Z x ⊤ - inner ℝ (nabla Z x (Z x)) (Z x) < 0) : False := by
  obtain ⟨V, e, ε, c, C, hV, hxV, hVU, hVsrc, hesm, heon, hε, hc, hC, hwt, hb⟩ :=
    exists_strict_function hU hxU hw hZ hgrad hZ0 hneg
  obtain ⟨f, O, m, hf, hf0, hfc, hfV, hO, hxO, hO1, hm, hmO⟩ := exists_bump hV hxV hVsrc
  have hpos : ∀ y ∈ S, y ∈ V → ε * chartSq (n := n) x y ≤ w y - w x + ε * chartSq (n := n) x y :=
    fun y hy hyV => by linarith [hside y ⟨hy, hVU hyV⟩]
  obtain ⟨X, hXsm, hXoff, -, hneg'⟩ := exists_field_integral_neg (y₀ := x)
    (s := min (ε * m) (1 / (C + 1))) hS hfin hsing hV
    (fun y hy hyV => hreg ⟨hy, hUW (hVU hyV)⟩) hesm heon hwt hf hf0 hfc hfV hO hO1 hc hC
    (min_le_right _ _)
    (fun y hy hyf hyO => (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (hmO y hyf hyO) hε.le).trans (hpos y hy (hfV hyf))))
    (fun y hy hyV _ => ⟨(mul_nonneg hε.le (chartSq_nonneg x y)).trans (hpos y hy hyV), hb y hyV⟩)
    hxO (by
      rw [chartSq_self, sub_self, mul_zero, add_zero]
      exact lt_min (by positivity) (by positivity)) hsupp
  rw [hst X (fun y _ => ((hXsm y).of_le (by simp)).contMDiffWithinAt)
    ⟨tsupport f, hfV.trans (hVU.trans hUW), hfc, fun y hy => (hXoff y hy).self_of_nhds⟩] at hneg'
  exact lt_irrefl _ hneg'

end FreeBoundaryYau
