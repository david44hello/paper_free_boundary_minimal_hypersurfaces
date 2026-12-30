-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Contact
public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A wall does not touch a strictly mean convex boundary at a regular interior point

The coordinate transverse to the boundary has a minimum on the wall at a touching point.  The second
derivative test along the curves of the wall contradicts the sign of the mean curvature of `∂M`.
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

/-- If `f 0 = 0`, `f` is differentiable at `0` and `g` is continuous at `0`, then `f g` has at `0`
the derivative `f' g 0`. -/
theorem hasDerivAt_mul_of_continuousAt {f g : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (hf0 : f 0 = 0) (hg : ContinuousAt g 0) : HasDerivAt (fun s => f s * g s) (f' * g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h := hf.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)
  refine h.congr fun t => ?_
  simp only [zero_add, hf0, zero_mul, sub_zero, smul_eq_mul]
  ring

/-- The second derivative at a local minimum is not negative. -/
theorem second_deriv_nonneg {φ φ' : ℝ → ℝ} {D : ℝ} (hφ : ∀ᶠ s in 𝓝 0, HasDerivAt φ (φ' s) s)
    (hφ' : HasDerivAt φ' D 0) (hmin : ∀ᶠ s in 𝓝 0, φ 0 ≤ φ s) : φ' 0 = 0 ∧ 0 ≤ D := by
  have hloc : IsLocalMin φ 0 := hmin
  have h0 : φ' 0 = 0 := hloc.hasDerivAt_eq_zero hφ.self_of_nhds
  refine ⟨h0, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have hd : deriv φ =ᶠ[𝓝 0] φ' := hφ.mono fun s hs => hs.deriv
  have hdd : deriv (deriv φ) 0 = D := by rw [hd.deriv_eq, hφ'.deriv]
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [hdd]; exact hneg)
    (by rw [hd.eq_of_nhds, h0]) hφ.self_of_nhds.continuousAt
  have hconst : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hloc, hmax] with s h1 h2 using le_antisymm h2 h1
  have h1 : deriv φ =ᶠ[𝓝 0] fun _ => 0 := by
    have h2 := hconst.deriv
    simpa using h2
  have h3 : deriv (deriv φ) 0 = 0 := by rw [h1.deriv_eq, deriv_const]
  linarith

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The chain rule along a curve in a sheet. -/
theorem hasDerivAt_comp_sheet {g : M → ℝ} {F : Euc n → M} {a : Euc n} {s : ℝ}
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g (F (s • a)))
    (hF : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) F (s • a)) :
    HasDerivAt (fun r : ℝ => g (F (r • a)))
      (mvfderiv (𝓡∂ (n + 1)) g (F (s • a)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a)) s := by
  have h1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (g ∘ F) (s • a) := hg.comp _ hF
  have h2 : DifferentiableAt ℝ (g ∘ F) (s • a) := h1.differentiableAt
  have h3 : HasDerivAt (fun r : ℝ => r • a) a s := by
    simpa using (hasDerivAt_id s).smul_const a
  have h4 := h2.hasFDerivAt.comp_hasDerivAt s h3
  have h5 : fderiv ℝ (g ∘ F) (s • a) a =
      mvfderiv (𝓡∂ (n + 1)) g (F (s • a)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a) := by
    have h6 := mvfderiv_comp_apply (g := g) (s • a) hg hF a
    rw [mvfderiv_eq_fderiv] at h6
    exact h6
  rw [h5] at h4
  exact h4

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The derivative of `⟨Y, e⟩` at a zero of `Y`. -/
theorem mvfderiv_inner_of_eq_zero {Y E : Field n M} {x : M} (hY : FieldSmoothAt ∞ Y x)
    (hE : FieldSmoothAt ∞ E x) (h0 : Y x = 0) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) (fun z => inner ℝ (Y z) (E z)) x v = inner ℝ (nabla Y x v) (E x) := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have h2 := (CovariantDerivative.isMetricCompatible_iff _).1
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)) (M := M))
    (x := x) (X := FiberBundle.extend (Euc (n + 1)) v) (FiberBundle.mdifferentiableAt_extend ..)
    (hY.mdifferentiableAt (by simp)) (hE.mdifferentiableAt (by simp))
  simp only [FiberBundle.extend_apply_self] at h2
  have h3 : mvfderiv (𝓡∂ (n + 1)) (fun z => inner ℝ (Y z) (E z)) x v =
      inner ℝ (nabla Y x v) (E x) + inner ℝ (Y x) (nabla E x v) := h2
  rw [h3, h0, inner_zero_left, add_zero]

/-- The coefficients of the velocity `dF(s a) a` in a smooth field are continuous. -/
theorem continuousAt_inner_velocity {F : Euc n → M} {E : Field n M} {x : M} {a : Euc n}
    (hF : ContMDiffOn (𝓡 n) (𝓡∂ (n + 1)) ∞ F (Metric.ball 0 1)) (hE : FieldSmoothAt ∞ E x)
    (hx : F ((0 : ℝ) • a) = x) (h0 : (0 : ℝ) • a ∈ Metric.ball (0 : Euc n) 1) :
    ContinuousAt (fun s : ℝ => inner ℝ (E (F (s • a)))
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a)) 0 := by
  set A : Set ℝ := {s | s • a ∈ Metric.ball (0 : Euc n) 1} with hA
  have hAo : IsOpen A := Metric.isOpen_ball.preimage (by fun_prop : Continuous fun s : ℝ => s • a)
  have h0A : (0 : ℝ) ∈ A := h0
  have hline : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ (fun s : ℝ => s • a) :=
    (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => s • a).contMDiff
  have hc : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)) ∞ (fun s : ℝ => F (s • a)) A :=
    hF.comp hline.contMDiffOn fun s hs => hs
  -- the unit vector field on the line
  have hone : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent 0
      (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    fun s => contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have htm := hc.contMDiffOn_tangentMapWithin (m := 0) (by simp) hAo.uniqueMDiffOn
  have hV : ContMDiffAt 𝓘(ℝ) (𝓡∂ (n + 1)).tangent 0
      (fun s : ℝ => (⟨F (s • a), mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a⟩ :
        TangentBundle (𝓡∂ (n + 1)) M)) 0 := by
    have h1 : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)).tangent 0 (fun s : ℝ => tangentMapWithin 𝓘(ℝ)
        (𝓡∂ (n + 1)) (fun s : ℝ => F (s • a)) A ⟨s, (1 : ℝ)⟩) A :=
      htm.comp hone.contMDiffOn fun s hs => hs
    refine (h1.contMDiffAt (hAo.mem_nhds h0A)).congr_of_eventuallyEq ?_
    filter_upwards [hAo.mem_nhds h0A] with s hs
    have h2 : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) F (s • a) :=
      (hF.contMDiffAt (Metric.isOpen_ball.mem_nhds hs)).mdifferentiableAt (by simp)
    have h3 : HasDerivAt (fun r : ℝ => r • a) a s := by
      simpa using (hasDerivAt_id s).smul_const a
    have h4 := mfderiv_comp_apply (g := F) s h2 (hline.mdifferentiableAt (by simp)) (1 : ℝ)
    have h5 : mfderiv 𝓘(ℝ) (𝓡 n) (fun r : ℝ => r • a) s (1 : ℝ) = a := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun r : ℝ => r • a) s (1 : ℝ) = a
      rw [fderiv_apply_one_eq_deriv, h3.deriv]
    rw [h5] at h4
    simp only [tangentMapWithin, mfderivWithin_of_isOpen hAo hs]
    exact congrArg (fun v => (⟨F (s • a), v⟩ : TangentBundle (𝓡∂ (n + 1)) M)) h4.symm
  have hEc : ContMDiffAt 𝓘(ℝ) (𝓡∂ (n + 1)).tangent 0 (fun s : ℝ => (⟨F (s • a), E (F (s • a))⟩ :
      TangentBundle (𝓡∂ (n + 1)) M)) 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ) (𝓡∂ (n + 1)) 0 (fun s : ℝ => F (s • a)) 0 :=
      (hc.contMDiffAt (hAo.mem_nhds h0A)).of_le (by simp)
    have h2 : FieldSmoothAt 0 E (F ((0 : ℝ) • a)) := by
      rw [hx]
      exact ContMDiffAt.of_le hE (by simp)
    exact ContMDiffAt.comp (g := fun z : M => (⟨z, E z⟩ : TangentBundle (𝓡∂ (n + 1)) M))
      (0 : ℝ) h2 h1
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  exact (ContMDiffAt.inner_bundle hEc hV).continuousAt

/-- **No regular interior touching point**: a regular interior point of `S` does not lie on `∂M` where the mean
curvature of `∂M` is positive. -/
theorem notMem_boundary_of_regInterior {S : Set M} {x : M} (hx : x ∈ regInterior n S)
    (hpos : BoundaryMeanCurvaturePos n x) : x ∉ (𝓡∂ (n + 1)).boundary M := by
  intro hxb
  have hfinP := finrank_tangentPlane hx
  obtain ⟨hxS, ⟨F, W, hW, hF0, hF, hF', hFe, hFS⟩, W₂, ν, hW₂, hxW₂, hν, hH⟩ := hx
  obtain ⟨U, e, Z, hU, hxU, hUsrc, hesm, heon, hZsm, hgrad, hZ0, hZx, hfinT, hdiv, -⟩ :=
    exists_boundary_gradient hxb hpos
  have h0ball : (0 : Euc n) ∈ Metric.ball (0 : Euc n) 1 := by simp
  have hFat : ∀ y ∈ Metric.ball (0 : Euc n) 1, MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) F y :=
    fun y hy => (hF.contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hrange : ∀ y ∈ Metric.ball (0 : Euc n) 1, tangentPlane n S (F y) =
      LinearMap.range (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y).toLinearMap := fun y hy =>
    tangentPlane_eq_range n hW hF hF' hFe hFS hy
  have hFmem : ∀ y ∈ Metric.ball (0 : Euc n) 1, F y ∈ S := fun y hy =>
    (hFS ▸ mem_image_of_mem F hy : F y ∈ S ∩ W).1
  -- the good neighborhood along each line through `0`
  have hline : ∀ a : Euc n, ∀ᶠ s : ℝ in 𝓝 0,
      s • a ∈ Metric.ball (0 : Euc n) 1 ∧ F (s • a) ∈ U ∩ W₂ := by
    intro a
    have h1 : Tendsto (fun s : ℝ => s • a) (𝓝 0) (𝓝 (0 : Euc n)) := by
      have h2 : ContinuousAt (fun s : ℝ => s • a) 0 := by fun_prop
      simpa using h2.tendsto
    have h3 : ContinuousAt F 0 := (hFat 0 h0ball).continuousAt
    have h4 : ∀ᶠ y in 𝓝 (0 : Euc n), F y ∈ U ∩ W₂ :=
      h3.eventually_mem ((hU.inter hW₂).mem_nhds (by rw [hF0]; exact ⟨hxU, hxW₂⟩))
    exact (h1.eventually (Metric.isOpen_ball.mem_nhds h0ball)).and (h1.eventually h4)
  -- `Z x` is a multiple of the unit normal of `S`
  have hν1 : ‖ν x‖ = 1 := hν.norm_eq x ⟨hxS, hxW₂⟩
  have hνsm : FieldSmoothAt ∞ ν x := hν.smooth.at hW₂ hxW₂
  set lam : ℝ := inner ℝ (Z x) (ν x) with hlam
  set Y : Field n M := fun y => Z y + (-lam) • ν y with hY
  have hYsm : FieldSmoothAt ∞ Y x := ContMDiffAt.add_section (hZsm x hxU)
    (FieldSmoothAt.smul (f := fun _ => -lam) contMDiffAt_const hνsm)
  -- the derivative of the transverse coordinate along the sheet
  have hφ : ∀ a : Euc n, ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt
      (fun r : ℝ => boundaryCoord (n := n) x (F (r • a)))
      (∑ i, inner ℝ (Y (F (s • a))) (e i (F (s • a))) *
        inner ℝ (e i (F (s • a))) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a)) s := by
    intro a
    filter_upwards [hline a] with s hs
    have h1 := hasDerivAt_comp_sheet (g := boundaryCoord (n := n) x) (a := a) (s := s)
      ((contMDiffAt_boundaryCoord (hUsrc hs.2.1)).mdifferentiableAt (by simp)) (hFat _ hs.1)
    have hνV : inner ℝ (ν (F (s • a))) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a) = 0 := by
      refine hν.normal _ ⟨hFmem _ hs.1, hs.2.2⟩ _ ?_
      rw [hrange _ hs.1]
      exact ⟨a, rfl⟩
    have h2 : mvfderiv (𝓡∂ (n + 1)) (boundaryCoord (n := n) x) (F (s • a))
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a) =
        ∑ i, inner ℝ (Y (F (s • a))) (e i (F (s • a))) *
          inner ℝ (e i (F (s • a))) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a) := by
      have h3 := (frameBasis (heon _ hs.2.1)).sum_inner_mul_inner (Y (F (s • a)))
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a)
      simp only [frameBasis_apply] at h3
      rw [h3, hY, inner_add_left, inner_smul_left, hνV, mul_zero, add_zero, hgrad _ hs.2.1]
    rw [h2] at h1
    exact h1
  -- the second derivative at the touching point
  have hφ' : ∀ a : Euc n, Y x = 0 → HasDerivAt
      (fun s : ℝ => ∑ i, inner ℝ (Y (F (s • a))) (e i (F (s • a))) *
        inner ℝ (e i (F (s • a))) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a))
      (∑ i, inner ℝ (nabla Y (F ((0 : ℝ) • a)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F ((0 : ℝ) • a) a))
          (e i (F ((0 : ℝ) • a))) *
        inner ℝ (e i (F ((0 : ℝ) • a))) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F ((0 : ℝ) • a) a)) 0 := by
    intro a hY0
    have hF0' : F ((0 : ℝ) • a) = x := by rw [zero_smul, hF0]
    have h0b : (0 : ℝ) • a ∈ Metric.ball (0 : Euc n) 1 := by rw [zero_smul]; exact h0ball
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine hasDerivAt_mul_of_continuousAt
      (f := fun s : ℝ => inner ℝ (Y (F (s • a))) (e i (F (s • a))))
      (g := fun s : ℝ => inner ℝ (e i (F (s • a))) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F (s • a) a))
      ?_ ?_ ?_
    · have h1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z => (inner ℝ (Y z) (e i z) : ℝ))
          (F ((0 : ℝ) • a)) := by
        rw [hF0']
        exact (hYsm.innerField (hesm i x hxU)).mdifferentiableAt (by simp)
      have h2 := hasDerivAt_comp_sheet h1 (hFat _ h0b)
      rw [mvfderiv_inner_of_eq_zero (by rw [hF0']; exact hYsm) (by rw [hF0']; exact hesm i x hxU)
        (by rw [hF0']; exact hY0)] at h2
      exact h2
    · have h1 : ∀ z : M, z = x → (inner ℝ (Y z) (e i z) : ℝ) = 0 := by
        rintro _ rfl
        rw [hY0, inner_zero_left]
      exact h1 _ hF0'
    · -- continuity of the velocity in the frame
      exact continuousAt_inner_velocity hF (hesm i x hxU) hF0' h0b
  -- the transverse coordinate has a minimum at the touching point
  have hmin : ∀ a : Euc n, ∀ᶠ s : ℝ in 𝓝 0,
      boundaryCoord (n := n) x (F ((0 : ℝ) • a)) ≤ boundaryCoord (n := n) x (F (s • a)) := by
    intro a
    have h1 : boundaryCoord (n := n) x (F ((0 : ℝ) • a)) = 0 := by
      rw [zero_smul, hF0]
      exact (mem_boundary_iff (mem_extChartAt_source x)).1 hxb
    filter_upwards [hline a] with s hs
    rw [h1]
    exact boundaryCoord_nonneg x (hUsrc hs.2.1)
  subst hF0
  have htan : ∀ v ∈ tangentPlane n S (F 0), inner ℝ (Z (F 0)) v = 0 := by
    intro v hv
    rw [hrange 0 h0ball] at hv
    obtain ⟨a, rfl⟩ := hv
    have h1 : IsLocalMin (fun s : ℝ => boundaryCoord (n := n) (F 0) (F (s • a))) 0 := hmin a
    have h0b : (0 : ℝ) • a ∈ Metric.ball (0 : Euc n) 1 := by rw [zero_smul]; exact h0ball
    have h0U : F ((0 : ℝ) • a) ∈ U := by rw [zero_smul]; exact hxU
    have h2 : ∀ q : Euc n, q = 0 → mvfderiv (𝓡∂ (n + 1)) (boundaryCoord (n := n) (F 0)) (F q)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F q a) = mvfderiv (𝓡∂ (n + 1)) (boundaryCoord (n := n) (F 0))
        (F 0) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F 0 a) := by
      rintro _ rfl
      rfl
    have h3 := h1.hasDerivAt_eq_zero (hasDerivAt_comp_sheet (a := a) (s := 0)
      ((contMDiffAt_boundaryCoord (hUsrc h0U)).mdifferentiableAt (by simp)) (hFat _ h0b))
    exact (hgrad _ hxU _).trans ((h2 _ (zero_smul ℝ a)).symm.trans h3)
  have hPT : tangentPlane n S (F 0) = boundaryTangent n (F 0) :=
    Submodule.eq_of_le_of_finrank_eq (fun v hv => (hZx v).symm.trans (htan v hv))
      (hfinP.trans hfinT.symm)
  -- `Z` is a multiple of the unit normal of `S`
  have hY0 : Y (F 0) = 0 := by
    have hνP : ν (F 0) ∈ (tangentPlane n S (F 0))ᗮ := by
      rw [Submodule.mem_orthogonal']
      exact hν.normal _ ⟨hxS, hxW₂⟩
    have hZP : Z (F 0) ∈ (tangentPlane n S (F 0))ᗮ := by
      rw [Submodule.mem_orthogonal']
      exact htan
    have hfin1 : finrank ℝ (tangentPlane n S (F 0))ᗮ = 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (tangentPlane n S (F 0))
      rw [hfinP, finrank_tangentSpace] at h1
      omega
    have hνne : (⟨ν (F 0), hνP⟩ : (tangentPlane n S (F 0))ᗮ) ≠ 0 := fun h => by
      have h1 : ν (F 0) = 0 := congrArg Subtype.val h
      simp [h1] at hν1
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ hνne).1 hfin1 ⟨Z (F 0), hZP⟩
    have hr' : r • ν (F 0) = Z (F 0) := congrArg Subtype.val hr
    have h2 : lam = r := by
      rw [hlam, ← hr', inner_smul_left, real_inner_self_eq_norm_sq, hν1]
      simp
    simp only [hY]
    rw [h2, ← hr', neg_smul, add_neg_cancel]
  -- the quadratic form of `∇ Y` on the tangent plane is nonnegative
  have hquad : ∀ v ∈ tangentPlane n S (F 0), 0 ≤ inner ℝ (nabla Y (F 0) v) v := by
    intro v hv
    rw [hrange 0 h0ball] at hv
    obtain ⟨a, rfl⟩ := hv
    have h1 := (second_deriv_nonneg (hφ a) (hφ' a hY0) (hmin a)).2
    have h2 : ∀ q : Euc n, q = 0 →
        ∑ i, inner ℝ (nabla Y (F q) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F q a)) (e i (F q)) *
          inner ℝ (e i (F q)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F q a) =
        inner ℝ (nabla Y (F 0) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F 0 a))
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F 0 a) := by
      rintro _ rfl
      have h3 := (frameBasis (heon _ hxU)).sum_inner_mul_inner
        (nabla Y (F 0) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F 0 a)) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F 0 a)
      simpa only [frameBasis_apply] using h3
    exact h1.trans_eq (h2 _ (zero_smul ℝ a))
  have hdivY : 0 ≤ divAlong Y (F 0) (tangentPlane n S (F 0)) :=
    Finset.sum_nonneg fun i _ => hquad _ (stdOrthonormalBasis ℝ (tangentPlane n S (F 0)) i).2
  have hsplit : divAlong Y (F 0) (tangentPlane n S (F 0)) =
      divAlong Z (F 0) (tangentPlane n S (F 0)) +
        (-lam) * divAlong ν (F 0) (tangentPlane n S (F 0)) := by
    unfold divAlong
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hY, nabla_add_const_smul (-lam) (hZsm _ hxU) hνsm, inner_add_left, inner_smul_left]
    rfl
  rw [hsplit, hH _ ⟨hxS, hxW₂⟩, mul_zero, add_zero, hPT] at hdivY
  exact absurd hdiv (not_lt.2 hdivY)

end FreeBoundaryYau
