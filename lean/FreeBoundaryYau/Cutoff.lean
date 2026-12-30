-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Connection
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The functions and fields that enter the test field of the maximum principle
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The squared distance to `x` in the preferred chart at `x`. -/
def chartSq (x y : M) : ℝ :=
  ‖extChartAt (𝓡∂ (n + 1)) x y - extChartAt (𝓡∂ (n + 1)) x x‖ ^ 2

theorem chartSq_nonneg (x y : M) : 0 ≤ chartSq (n := n) x y := by
  unfold chartSq; positivity

theorem chartSq_self (x : M) : chartSq (n := n) x x = 0 := by simp [chartSq]

theorem chartSq_pos {x y : M} (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source) (hxy : y ≠ x) :
    0 < chartSq (n := n) x y := by
  have h : extChartAt (𝓡∂ (n + 1)) x y - extChartAt (𝓡∂ (n + 1)) x x ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hxy ((extChartAt (𝓡∂ (n + 1)) x).injOn hy (mem_extChartAt_source x) h)
  unfold chartSq
  positivity

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

theorem contMDiffAt_chartSq {x y : M} (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (chartSq (n := n) x) y := by
  have h1 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) ∞ (extChartAt (𝓡∂ (n + 1)) x) y :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)
  have h2 : ContDiff ℝ ∞ fun v : Euc (n + 1) => ‖v - extChartAt (𝓡∂ (n + 1)) x x‖ ^ 2 :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact ContMDiffAt.comp (g := fun v : Euc (n + 1) => ‖v - extChartAt (𝓡∂ (n + 1)) x x‖ ^ 2) y
    h2.contMDiff.contMDiffAt h1

theorem mvfderiv_chartSq_self (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) (chartSq (n := n) x) x v = 0 := by
  have h1 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) x :=
    mdifferentiableAt_extChartAt (mem_chart_source _ x)
  have h2 : HasFDerivAt (fun v : Euc (n + 1) => ‖v - extChartAt (𝓡∂ (n + 1)) x x‖ ^ 2)
      (0 : Euc (n + 1) →L[ℝ] ℝ) (extChartAt (𝓡∂ (n + 1)) x x) := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) (extChartAt (𝓡∂ (n + 1)) x x)).sub_const
      (extChartAt (𝓡∂ (n + 1)) x x)).norm_sq
    exact HasFDerivAt.congr_fderiv h (by simp)
  have h3 := mvfderiv_comp_apply (g := fun v : Euc (n + 1) =>
    ‖v - extChartAt (𝓡∂ (n + 1)) x x‖ ^ 2) x h2.differentiableAt.mdifferentiableAt h1 v
  refine h3.trans ?_
  rw [mvfderiv_eq_fderiv, h2.fderiv]
  rfl

/-- The chain rule for a real function of a real function on `M`. -/
theorem mvfderiv_comp_real {g : ℝ → ℝ} {u : M → ℝ} {y : M} (hg : DifferentiableAt ℝ g (u y))
    (hu : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) u y) (v : TangentSpace (𝓡∂ (n + 1)) y) :
    mvfderiv (𝓡∂ (n + 1)) (fun z => g (u z)) y v =
      deriv g (u y) * mvfderiv (𝓡∂ (n + 1)) u y v := by
  have h := mvfderiv_comp_apply (g := g) y hg.mdifferentiableAt hu v
  refine h.trans ?_
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ g (u y) (mvfderiv (𝓡∂ (n + 1)) u y v) = _
  rw [← fderiv_eq_deriv_mul]

theorem deriv_expNegInvGlue_of_nonpos {t : ℝ} (ht : t ≤ 0) : deriv expNegInvGlue t = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
  rw [expNegInvGlue.zero_of_nonpos ht]
  exact expNegInvGlue.nonneg s

theorem deriv_expNegInvGlue_of_pos {t : ℝ} (ht : 0 < t) :
    deriv expNegInvGlue t = expNegInvGlue t * (t ^ 2)⁻¹ := by
  have h1 : expNegInvGlue =ᶠ[𝓝 t] fun s => Real.exp (-s⁻¹) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [expNegInvGlue, not_le.2 hs]
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
    have h := (hasDerivAt_inv ht.ne').neg.exp
    simpa using h
  rw [h1.deriv_eq, h2.deriv, h1.eq_of_nhds]

theorem expNegInvGlue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos]
    exact (inv_pos.2 (not_le.1 h)).le

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

theorem inner_gradField {e : Fin (n + 1) → Field n M} {y : M}
    (he : Orthonormal ℝ fun i => e i y) (q : M → ℝ) (v : TangentSpace (𝓡∂ (n + 1)) y) :
    inner ℝ (gradField e q y) v = mvfderiv (𝓡∂ (n + 1)) q y v := by
  have h : v = ∑ i, inner ℝ (e i y) v • e i y := by
    have h1 := (frameBasis he).sum_repr' v
    simp only [frameBasis_apply] at h1
    exact h1.symm
  conv_rhs => rw [h, map_sum]
  rw [gradField, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem fieldSmoothAt_gradField {e : Fin (n + 1) → Field n M} {q : M → ℝ} {y : M}
    (he : ∀ i, FieldSmoothAt ∞ (e i) y) (hq : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ q y) :
    FieldSmoothAt ∞ (gradField e q) y :=
  FieldSmoothAt.sum fun i _ =>
    FieldSmoothAt.smul (ContMDiffAt.mvfderiv hq (he i) (by simp)) (he i)

end FreeBoundaryYau
