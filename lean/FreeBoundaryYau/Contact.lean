-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Touching

/-!
# Contact with the boundary of `M` and with level sets of a distance-like function

The strict maximum principle in the two forms that Corollary 1.2 needs.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- In the preferred chart at `x` the boundary points are those with vanishing coordinate `0`. -/
theorem mem_boundary_iff {x z : M} (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x).source) :
    z ∈ (𝓡∂ (n + 1)).boundary M ↔ (extChartAt (𝓡∂ (n + 1)) x z) 0 = 0 := by
  have hzt : extChartAt (𝓡∂ (n + 1)) x z ∈ (extChartAt (𝓡∂ (n + 1)) x).target :=
    (extChartAt (𝓡∂ (n + 1)) x).map_source hz
  rw [extChartAt_source] at hz
  have h := ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ (n + 1)) (n := ∞)
    (by simp) (chart_mem_atlas _ x) hz
  have ht : ((chartAt (EuclideanHalfSpace (n + 1)) x).extend (𝓡∂ (n + 1))).target =
      (𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) x).target ∩
        range (𝓡∂ (n + 1)) := OpenPartialHomeomorph.extend_target _
  rw [ht, interior_inter, ((chartAt (EuclideanHalfSpace (n + 1)) x).open_target.preimage
    (𝓡∂ (n + 1)).continuous_symm).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace] at h
  have hzt' : extChartAt (𝓡∂ (n + 1)) x z ∈
      (𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) x).target ∩
        range (𝓡∂ (n + 1)) := ht ▸ hzt
  have h0 : 0 ≤ (extChartAt (𝓡∂ (n + 1)) x z) 0 := by
    have h1 := hzt'.2
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  have h2 : (𝓡∂ (n + 1)).IsInteriorPoint z ↔ 0 < (extChartAt (𝓡∂ (n + 1)) x z) 0 :=
    h.trans ⟨fun h3 => h3.2, fun h3 => ⟨hzt'.1, h3⟩⟩
  change (𝓡∂ (n + 1)).IsBoundaryPoint z ↔ _
  rw [(𝓡∂ (n + 1)).isBoundaryPoint_iff_not_isInteriorPoint, h2, not_lt]
  exact ⟨fun h3 => le_antisymm h3 h0, fun h3 => h3.le⟩

/-- The derivative of a function that vanishes on `∂M` vanishes on the tangent vectors of `∂M`. -/
theorem mvfderiv_eq_zero_of_boundary {f : M → ℝ} {y : M} (hy : y ∈ (𝓡∂ (n + 1)).boundary M)
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f y)
    (h0 : ∀ᶠ z in 𝓝 y, z ∈ (𝓡∂ (n + 1)).boundary M → f z = 0)
    {v : TangentSpace (𝓡∂ (n + 1)) y} (hv : normalCoord v = 0) :
    mvfderiv (𝓡∂ (n + 1)) f y v = 0 := by
  set φ := extChartAt (𝓡∂ (n + 1)) y with hφ
  set p := φ y with hp
  have hp0 : p 0 = 0 := (mem_boundary_iff (mem_extChartAt_source y)).1 hy
  let v' : Euc (n + 1) := v
  have hv' : v' 0 = 0 := hv
  have h1 : HasFDerivWithinAt (f ∘ φ.symm) (mvfderiv (𝓡∂ (n + 1)) f y : Euc (n + 1) →L[ℝ] ℝ)
      (range (𝓡∂ (n + 1))) p := by
    have h2 := hf.hasMFDerivAt.2
    exact h2
  -- the line through `p` in the direction `v` stays in the boundary of the half space
  have hline : ∀ t : ℝ, (p + t • v') 0 = 0 := fun t => by
    change p 0 + t * v' 0 = 0
    rw [hp0, hv', mul_zero, add_zero]
  have hmaps : ∀ t : ℝ, p + t • v' ∈ range (𝓡∂ (n + 1)) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hline t).ge
  have hγ : HasDerivAt (fun t : ℝ => p + t • v') v' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add p
  have h1' : HasFDerivWithinAt (f ∘ φ.symm) (mvfderiv (𝓡∂ (n + 1)) f y : Euc (n + 1) →L[ℝ] ℝ)
      (range (𝓡∂ (n + 1))) (p + (0 : ℝ) • v') := by simpa using h1
  have h3 : HasDerivAt (fun t : ℝ => (f ∘ φ.symm) (p + t • v'))
      ((mvfderiv (𝓡∂ (n + 1)) f y : Euc (n + 1) →L[ℝ] ℝ) v') 0 := by
    have h4 := h1'.comp_hasDerivWithinAt (0 : ℝ) (hγ.hasDerivWithinAt (s := univ))
      fun t _ => hmaps t
    exact hasDerivWithinAt_univ.1 h4
  have h5 : (fun t : ℝ => (f ∘ φ.symm) (p + t • v')) =ᶠ[𝓝 0] fun _ => 0 := by
    have hγc : ContinuousAt (fun t : ℝ => p + t • v') 0 := hγ.continuousAt
    have hγ0 : p + (0 : ℝ) • v' = p := by simp
    have hγw : Tendsto (fun t : ℝ => p + t • v') (𝓝 0) (𝓝[range (𝓡∂ (n + 1))] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hmaps⟩
      have := hγc.tendsto
      rwa [hγ0] at this
    have hsymm : Tendsto (fun t : ℝ => φ.symm (p + t • v')) (𝓝 0) (𝓝 y) := by
      have h6 : Tendsto φ.symm (𝓝[range (𝓡∂ (n + 1))] p) (𝓝 y) := by
        have h7 := (continuousAt_extChartAt_symm (I := 𝓡∂ (n + 1)) y).tendsto
        rw [extChartAt_to_inv] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      exact h6.comp hγw
    filter_upwards [hsymm.eventually h0, hγw.eventually (extChartAt_target_mem_nhdsWithin y)]
      with t ht htt
    refine ht ((mem_boundary_iff (φ.map_target htt)).2 ?_)
    rw [φ.right_inv htt]
    exact hline t
  exact h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h5)

/-- The coordinate transverse to the boundary in the preferred chart at `x`. -/
def boundaryCoord (x y : M) : ℝ := (extChartAt (𝓡∂ (n + 1)) x y) 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem boundaryCoord_nonneg (x : M) {y : M} (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source) :
    0 ≤ boundaryCoord (n := n) x y := by
  have h : extChartAt (𝓡∂ (n + 1)) x y ∈ range (𝓡∂ (n + 1)) :=
    extChartAt_target_subset_range x ((extChartAt (𝓡∂ (n + 1)) x).map_source hy)
  rw [range_modelWithCornersEuclideanHalfSpace] at h
  exact h

theorem contMDiffAt_boundaryCoord {x y : M} (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (boundaryCoord (n := n) x) y := by
  have h1 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) ∞ (extChartAt (𝓡∂ (n + 1)) x) y :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)
  exact ContMDiffAt.comp (g := fun v : Euc (n + 1) => v 0) y
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff (n := ∞)).contMDiff.contMDiffAt h1

theorem mvfderiv_boundaryCoord (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) (boundaryCoord (n := n) x) x v = normalCoord v := by
  have h1 := ((contMDiffAt_boundaryCoord (n := n)
    (mem_extChartAt_source x)).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have h2 : HasFDerivWithinAt (boundaryCoord (n := n) x ∘ (extChartAt (𝓡∂ (n + 1)) x).symm)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) : Euc (n + 1) →L[ℝ] ℝ)
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x x) := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivWithinAt.congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x] with z hz
      simp only [Function.comp_apply, boundaryCoord, (extChartAt (𝓡∂ (n + 1)) x).right_inv hz]
      rfl
    · simp only [Function.comp_apply, boundaryCoord, extChartAt_to_inv]
      rfl
  have h3 : UniqueDiffWithinAt ℝ (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x x) :=
    (𝓡∂ (n + 1)).uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h4 : (mvfderiv (𝓡∂ (n + 1)) (boundaryCoord (n := n) x) x : Euc (n + 1) →L[ℝ] ℝ) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) := h3.eq h1 h2
  exact congrArg (fun L : Euc (n + 1) →L[ℝ] ℝ => L v) h4

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The covariant derivative of a field that vanishes on `∂M` vanishes in the directions tangent to
`∂M`. -/
theorem nabla_eq_zero_of_boundary {Y : Field n M} {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (hY : FieldSmoothAt ∞ Y x) (h0 : ∀ᶠ z in 𝓝 x, z ∈ (𝓡∂ (n + 1)).boundary M → Y z = 0)
    {v : TangentSpace (𝓡∂ (n + 1)) x} (hv : normalCoord v = 0) : nabla Y x v = 0 := by
  obtain ⟨U, e, hU, hxU, hesm, heon⟩ := exists_orthonormal_frame (n := n) x
  have hYx : Y x = 0 := h0.self_of_nhds hx
  -- each coefficient `⟨∇_v Y, e i⟩` is the derivative of `⟨Y, e i⟩`
  have hcoef : ∀ i, inner ℝ (nabla Y x v) (e i x) = 0 := by
    intro i
    have h1 : mvfderiv (𝓡∂ (n + 1)) (fun z => inner ℝ (Y z) (e i z)) x v = 0 := by
      refine mvfderiv_eq_zero_of_boundary hx
        ((hY.innerField (hesm i x hxU)).mdifferentiableAt (by simp)) ?_ hv
      filter_upwards [h0] with z hz hzb
      rw [hz hzb, inner_zero_left]
    have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
        (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
    have h2 := (CovariantDerivative.isMetricCompatible_iff _).1
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)) (M := M))
      (x := x) (X := FiberBundle.extend (Euc (n + 1)) v)
      (FiberBundle.mdifferentiableAt_extend ..)
      (hY.mdifferentiableAt (by simp)) ((hesm i x hxU).mdifferentiableAt (by simp))
    simp only [FiberBundle.extend_apply_self] at h2
    have h3 : mvfderiv (𝓡∂ (n + 1)) (fun z => inner ℝ (Y z) (e i z)) x v =
        inner ℝ (nabla Y x v) (e i x) + inner ℝ (Y x) (nabla (e i) x v) := h2
    rw [h1, hYx, inner_zero_left, add_zero] at h3
    exact h3.symm
  have h4 := (frameBasis (heon x hxU)).sum_repr' (nabla Y x v)
  rw [← h4]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [frameBasis_apply, real_inner_comm, hcoef i, zero_smul]

/-- If `G` has length one near `x`, then `∇_v G` is orthogonal to `G`. -/
theorem inner_nabla_self {G : Field n M} {x : M} (hG : FieldSmoothAt ∞ G x)
    (h1 : ∀ᶠ z in 𝓝 x, ‖G z‖ = 1) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    inner ℝ (nabla G x v) (G x) = 0 := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have h2 := (CovariantDerivative.isMetricCompatible_iff _).1
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)) (M := M))
    (x := x) (X := FiberBundle.extend (Euc (n + 1)) v)
      (FiberBundle.mdifferentiableAt_extend ..)
    (hG.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
  simp only [FiberBundle.extend_apply_self] at h2
  have h3 : mvfderiv (𝓡∂ (n + 1)) (fun z => inner ℝ (G z) (G z)) x v =
      inner ℝ (nabla G x v) (G x) + inner ℝ (G x) (nabla G x v) := h2
  have h4 : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z => (inner ℝ (G z) (G z) : ℝ)) x
      (0 : TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace 𝓘(ℝ) (inner ℝ (G x) (G x) : ℝ)) := by
    refine (hasMFDerivAt_const (I := 𝓡∂ (n + 1)) (I' := 𝓘(ℝ)) (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z hz
    rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have h5 : mvfderiv (𝓡∂ (n + 1)) (fun z => inner ℝ (G z) (G z)) x v = 0 := by
    simp [mvfderiv, h4.mfderiv]
  rw [h5, real_inner_comm (nabla G x v) (G x)] at h3
  linarith

section White

variable [NeZero n] [MeasurableSpace M] [BorelSpace M]

/-- The facts about a wall that the contact argument uses. -/
theorem IsWall.null_sing (hn : 7 ≤ n) {S : Set M} (hS : IsWall n S) : μHE[n] (sing n S) = 0 := by
  have hdim : dimH (sing n S) < ((n : ℕ) : ℝ≥0∞) :=
    hS.dim_sing.trans_lt (by exact_mod_cast (by omega : n - 7 < n))
  have h := hausdorffMeasure_of_dimH_lt (d := ((n : ℕ) : NNReal)) (by exact_mod_cast hdim)
  rw [NNReal.coe_natCast] at h
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, h, smul_zero]

theorem reg_inter_subset {S W : Set M} (hdisj : Disjoint W (freeBoundary n S)) :
    reg n S ∩ W ⊆ regInterior n S := by
  rintro y ⟨hy | hy, hyW⟩
  · exact hy
  · exact absurd (subset_closure hy) (disjoint_left.1 hdisj hyW)

omit [NeZero n] [MeasurableSpace M] [BorelSpace M] in
/-- **The gradient of the boundary coordinate.**  At a point `x` of `∂M` where `∂M` has positive mean
curvature, let `Z` be the gradient of the coordinate transverse to the boundary.  It is nonzero, it
is orthogonal to `∂M`, and the traces of `∇ Z` over the tangent space of `∂M` are negative. -/
theorem exists_boundary_gradient {x : M} (hxb : x ∈ (𝓡∂ (n + 1)).boundary M)
    (hpos : BoundaryMeanCurvaturePos n x) :
    ∃ (U : Set M) (e : Fin (n + 1) → Field n M) (Z : Field n M), IsOpen U ∧ x ∈ U ∧
      U ⊆ (extChartAt (𝓡∂ (n + 1)) x).source ∧ (∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) ∧
      (∀ y ∈ U, Orthonormal ℝ fun i => e i y) ∧ (∀ y ∈ U, FieldSmoothAt ∞ Z y) ∧
      (∀ y ∈ U, ∀ v, inner ℝ (Z y) v = mvfderiv (𝓡∂ (n + 1)) (boundaryCoord (n := n) x) y v) ∧
      Z x ≠ 0 ∧ (∀ v, inner ℝ (Z x) v = normalCoord v) ∧ finrank ℝ (boundaryTangent n x) = n ∧
      divAlong Z x (boundaryTangent n x) < 0 ∧
      ‖Z x‖ ^ 2 * divAlong Z x ⊤ - inner ℝ (nabla Z x (Z x)) (Z x) < 0 := by
  obtain ⟨W₁, η, hW₁, hxW₁, hηs, hη, hpos⟩ := hpos
  obtain ⟨U₀, e, hU₀, hxU₀, hesm, heon⟩ := exists_orthonormal_frame (n := n) x
  set w : M → ℝ := boundaryCoord (n := n) x with hw
  set Z : Field n M := gradField e w with hZ
  set U : Set M := W₁ ∩ U₀ ∩ (extChartAt (𝓡∂ (n + 1)) x).source with hUdef
  have hU : IsOpen U := (hW₁.inter hU₀).inter (isOpen_extChartAt_source x)
  have hxU : x ∈ U := ⟨⟨hxW₁, hxU₀⟩, mem_extChartAt_source x⟩
  have hwsm : ∀ y ∈ U, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w y := fun y hy =>
    contMDiffAt_boundaryCoord hy.2
  have hZsm : ∀ y ∈ U, FieldSmoothAt ∞ Z y := fun y hy =>
    fieldSmoothAt_gradField (fun i => hesm i y hy.1.2) (hwsm y hy)
  have hηsm : ∀ y ∈ U, FieldSmoothAt ∞ η y := fun y hy => hηs.at hW₁ hy.1.1
  have hgrad : ∀ y ∈ U, ∀ v, inner ℝ (Z y) v = mvfderiv (𝓡∂ (n + 1)) w y v := fun y hy v =>
    inner_gradField (heon y hy.1.2) w v
  have hwx : w x = 0 := (mem_boundary_iff (mem_extChartAt_source x)).1 hxb
  -- along `∂M` the gradient is a multiple of the inward normal
  have hpar : ∀ y ∈ U, y ∈ (𝓡∂ (n + 1)).boundary M → Z y = inner ℝ (Z y) (η y) • η y := by
    intro y hy hyb
    have hηy := hη y ⟨hyb, hy.1.1⟩
    have htan : ∀ v : TangentSpace (𝓡∂ (n + 1)) y, normalCoord v = 0 → inner ℝ (Z y) v = 0 := by
      intro v hv
      rw [hgrad y hy]
      refine mvfderiv_eq_zero_of_boundary hyb ((hwsm y hy).mdifferentiableAt (by simp)) ?_ hv
      filter_upwards [hU.mem_nhds hy] with z hz hzb using (mem_boundary_iff hz.2).1 hzb
    have hadd : ∀ a b : TangentSpace (𝓡∂ (n + 1)) y,
        normalCoord (a + b) = normalCoord a + normalCoord b := fun a b => rfl
    have hsmul : ∀ (r : ℝ) (a : TangentSpace (𝓡∂ (n + 1)) y),
        normalCoord (r • a) = r * normalCoord a := fun r a => rfl
    -- decompose an arbitrary vector into a boundary part and a multiple of the normal
    refine ext_inner_right ℝ fun v => ?_
    set r := normalCoord v / normalCoord (η y) with hr
    have hv0 : normalCoord (v + (-r) • η y) = 0 := by
      rw [hadd, hsmul, hr]
      field_simp [hηy.2.1.ne']
      ring
    have h1 := htan _ hv0
    have h2 := hηy.2.2 _ hv0
    rw [inner_add_right, inner_smul_right] at h1 h2
    rw [real_inner_self_eq_norm_sq, hηy.1] at h2
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    have h3 : inner ℝ (η y) v = r := by linarith
    rw [h3]
    linarith
  have hηx := hη x ⟨hxb, hxW₁⟩
  set lam : ℝ := inner ℝ (Z x) (η x) with hlam
  have hlampos : 0 < lam := by
    rw [hlam, hgrad x hxU, hw, mvfderiv_boundaryCoord]
    exact hηx.2.1
  have hZx : Z x = lam • η x := hpar x hxU hxb
  have hZ0 : Z x ≠ 0 := by
    rw [hZx]
    exact smul_ne_zero hlampos.ne' fun h => by simpa [h] using hηx.1
  have hZnorm : ‖Z x‖ = lam := by
    rw [hZx, norm_smul, hηx.1, mul_one, Real.norm_of_nonneg hlampos.le]
  -- the derivative of `Z` in boundary directions
  have hder : ∀ v : TangentSpace (𝓡∂ (n + 1)) x, normalCoord v = 0 →
      inner ℝ (nabla Z x v) v = lam * inner ℝ (nabla η x v) v := by
    intro v hv
    have hfsm : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => -inner ℝ (Z y) (η y)) x :=
      ((hZsm x hxU).innerField (hηsm x hxU)).neg
    have hYsm : FieldSmoothAt ∞ (fun y => (-inner ℝ (Z y) (η y)) • η y) x :=
      FieldSmoothAt.smul hfsm (hηsm x hxU)
    have h1 := nabla_eq_zero_of_boundary hxb (Y := fun y => Z y + (-inner ℝ (Z y) (η y)) • η y)
      (ContMDiffAt.add_section (hZsm x hxU) hYsm) (by
        filter_upwards [hU.mem_nhds hxU] with y hy hyb
        rw [neg_smul, ← hpar y hy hyb, add_neg_cancel]) hv
    rw [nabla_add (hZsm x hxU) hYsm, nabla_smul hfsm (hηsm x hxU)] at h1
    have h2 := congrArg (fun a => inner ℝ a v) h1
    simp only [inner_add_left, inner_smul_left, inner_zero_left, hηx.2.2 v hv, mul_zero, add_zero,
      RCLike.conj_to_real] at h2
    linarith
  -- the hyperplane orthogonal to `Z x` is the tangent space of the boundary
  have hmemT : ∀ v : TangentSpace (𝓡∂ (n + 1)) x, v ∈ boundaryTangent n x ↔ normalCoord v = 0 :=
    fun v => Iff.rfl
  have hfinT : finrank ℝ (boundaryTangent n x) = n := by
    have h1 : boundaryTangent n x = (ℝ ∙ η x)ᗮ := by
      ext v
      rw [hmemT, Submodule.mem_orthogonal_singleton_iff_inner_right]
      refine ⟨fun hv => hηx.2.2 v hv, fun hv => ?_⟩
      have h2 : inner ℝ (Z x) v = 0 := by rw [hZx, inner_smul_left, hv, mul_zero]
      rwa [hgrad x hxU, hw, mvfderiv_boundaryCoord] at h2
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ η x)
    rw [← h1, finrank_span_singleton (fun h => by simpa [h] using hηx.1),
      finrank_tangentSpace] at h2
    omega
  have hdivZ : divAlong Z x (boundaryTangent n x) = lam * divAlong η x (boundaryTangent n x) := by
    unfold divAlong
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => hder _ ?_
    exact (hmemT _).1 (stdOrthonormalBasis ℝ (boundaryTangent n x) i).2
  have hdivtop : divAlong Z x (boundaryTangent n x) =
      divAlong Z x ⊤ - inner ℝ (nabla Z x (η x)) (η x) := by
    rw [divAlong_eq (heon x hxU₀) hηx.1 (fun v hv => hηx.2.2 v hv) hfinT,
      divAlong_top (heon x hxU₀)]
  have h4 : divAlong η x (boundaryTangent n x) < 0 := by linarith
  have h5 : lam * divAlong η x (boundaryTangent n x) < 0 := mul_neg_of_pos_of_neg hlampos h4
  refine ⟨U, e, Z, hU, hxU, fun y hy => hy.2, fun i y hy => hesm i y hy.1.2,
    fun y hy => heon y hy.1.2, hZsm, hgrad, hZ0, fun v => ?_, hfinT, by rw [hdivZ]; exact h5, ?_⟩
  · rw [hgrad x hxU, hw, mvfderiv_boundaryCoord]
  · have h1 : inner ℝ (nabla Z x (Z x)) (Z x) = lam ^ 2 * inner ℝ (nabla Z x (η x)) (η x) := by
      have h2 : nabla Z x (lam • η x) = lam • nabla Z x (η x) := by
        rw [← nablaL_apply, map_smul, nablaL_apply]
      rw [hZx, h2, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    have h3 : ‖Z x‖ ^ 2 * divAlong Z x ⊤ - inner ℝ (nabla Z x (Z x)) (Z x) =
        lam ^ 2 * (lam * divAlong η x (boundaryTangent n x)) := by
      rw [h1, hZnorm, ← hdivZ, hdivtop]
      ring
    rw [h3]
    have h4 : divAlong η x (boundaryTangent n x) < 0 := by linarith
    have h5 : lam * divAlong η x (boundaryTangent n x) < 0 := mul_neg_of_pos_of_neg hlampos h4
    exact mul_neg_of_pos_of_neg (by positivity) h5

/-- **White's maximum principle at a level set.**  Let `S` be a wall that is stationary in `W`, and
let `u` be a smooth function on `W` with gradient `G` of length one and `u ≥ u x` on `S`.  Then
`Δ u x` is not negative. -/
theorem laplacian_nonneg (hn : 7 ≤ n) {S W : Set M} (hS : IsWall n S) (hW : IsOpen W)
    (hst : IsStationaryIn n S W) (hdisj : Disjoint W (freeBoundary n S)) {x : M} (hx : x ∈ S ∩ W)
    {u : M → ℝ} {G : Field n M} (hu : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u W)
    (hG : FieldSmoothOn ∞ G W)
    (hgrad : ∀ y ∈ W, ‖G y‖ = 1 ∧ ∀ v, inner ℝ (G y) v = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) u y v)
    (hside : ∀ y ∈ S ∩ W, u x ≤ u y) : 0 ≤ divAlong G x ⊤ := by
  by_contra hneg
  rw [not_le] at hneg
  refine not_touching hS.isClosed hS.finite_mass (hS.support x hx.1) (hS.null_sing hn) hst
    (reg_inter_subset hdisj) hW hx.2 subset_rfl (fun y hy => hu.contMDiffAt (hW.mem_nhds hy))
    (fun y hy => hG.at hW hy) (fun y hy v => (hgrad y hy).2 v)
    (fun h => by simpa [h] using (hgrad x hx.2).1) hside ?_
  rw [(hgrad x hx.2).1, inner_nabla_self (hG.at hW hx.2) (by
    filter_upwards [hW.mem_nhds hx.2] with z hz using (hgrad z hz).1)]
  linarith

end White

end FreeBoundaryYau
