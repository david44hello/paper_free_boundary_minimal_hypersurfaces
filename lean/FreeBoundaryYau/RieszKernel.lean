-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Hessian
public import FreeBoundaryYau.Kernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The modified Riesz kernel

Step 0 in the proof of Theorem 3.3.  The kernel `K` with `K'(r) = - r ^ (1 - n) exp (l r)` of a
distance function has negative Hessian traces over all hyperplanes, with a margin that absorbs the
mean curvature term.
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **The trace estimate for the modified Riesz kernel.**  Let `n ≥ 1`, and let `r > 0` be a smooth function with
gradient of length one whose Hessian traces over hyperplanes are at least `(n - |∇^T r|²) / r - C r`,
as for the distance to a point.  Let `K' = - w` with `w(t) = exp (l t) / t ^ (n - 1)`.  If `l r ≤ n`,
then for every hyperplane, given by its unit normal `ν`, and every `A₀`,
`tr ∇² (K ∘ r) + A₀ |∇ (K ∘ r)| ≤ (- l + A₀ + C r) w(r)`. -/
theorem hypTrace_rieszKernel_le (hn : 1 ≤ n) {e : Fin (n + 1) → Field n M} {V : Set M}
    (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y)
    (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y) {r : M → ℝ}
    (hr : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ r y) (hr0 : ∀ y ∈ V, 0 < r y)
    (hr1 : ∀ y ∈ V, ‖gradField e r y‖ = 1) {l C A₀ : ℝ} {K : ℝ → ℝ}
    (hK : ∀ t, 0 < t → HasDerivAt K (-(Real.exp (l * t) / t ^ (n - 1))) t) {y : M} (hy : y ∈ V)
    (hl : l * r y ≤ n) {ν : Fin (n + 1) → ℝ} (hν : ∑ i, ν i ^ 2 = 1)
    (hhess : ((n : ℝ) - hypSq ν fun i => mvfderiv (𝓡∂ (n + 1)) r y (e i y)) / r y - C * r y ≤
      hypTrace ν fun i j => hess e r y (e i y) (e j y)) :
    hypTrace ν (fun i j => hess e (fun z => K (r z)) y (e i y) (e j y))
        + A₀ * ‖gradField e (fun z => K (r z)) y‖ ≤
      (-l + A₀ + C * r y) * (Real.exp (l * r y) / r y ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hK ⊢
  have hρ := hr0 y hy
  set ρ : ℝ := r y with hρdef
  set w : ℝ := Real.exp (l * ρ) / ρ ^ m with hw
  have hw0 : 0 < w := by positivity
  -- the second derivative of the kernel
  have hK2 : HasDerivAt (fun t => -(Real.exp (l * t) / t ^ m)) (w * (m / ρ - l)) ρ := by
    have h1 : HasDerivAt (fun t => Real.exp (l * t)) (Real.exp (l * ρ) * l) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul l).exp
    have h2 : HasDerivAt (fun t : ℝ => t ^ m) (m * ρ ^ (m - 1)) ρ := by
      simpa using hasDerivAt_pow m ρ
    refine ((h1.fun_div h2 (by positivity)).neg).congr_deriv ?_
    rw [hw]
    rcases m with - | m
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have hKs : ContDiffAt ℝ ∞ (fun t => -(Real.exp (l * t) / t ^ m)) ρ :=
    (((contDiffAt_const.mul contDiffAt_id).exp).div (contDiffAt_id.pow m)
      (pow_ne_zero m hρ.ne')).neg
  have h1 : ∀ v v', hess e (fun z => K (r z)) y v v' = -w * hess e r y v v' +
      w * (m / ρ - l) * (mvfderiv (𝓡∂ (m + 1 + 1)) r y v * mvfderiv (𝓡∂ (m + 1 + 1)) r y v') :=
    fun v v' => hess_comp (g := K) (g' := fun t => -(Real.exp (l * t) / t ^ m)) hV hesm hr
      (fun z hz => hK _ (hr0 z hz)) hy (heon y hy) hKs hK2 v v'
  have h2 : ‖gradField e (fun z => K (r z)) y‖ = w := by
    rw [gradField_comp (hK _ hρ) ((hr y hy).mdifferentiableAt (by simp)), norm_smul, hr1 y hy,
      mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hw0]
  set t : ℝ := hypSq ν fun i => mvfderiv (𝓡∂ (m + 1 + 1)) r y (e i y) with ht
  have ht0 : 0 ≤ t := hypSq_nonneg hν _
  have ht1 : t ≤ 1 := by
    refine (hypSq_le _).trans (le_of_eq ?_)
    have h3 := (frameBasis (heon y hy)).sum_sq_norm_inner_left (gradField e r y)
    simp only [frameBasis_apply, inner_gradField (heon y hy), Real.norm_eq_abs, sq_abs,
      hr1 y hy, one_pow] at h3
    exact h3
  simp only [h1, h2, hypTrace_add, hypTrace_const_mul, hypTrace_mul_self]
  rw [← ht]
  have h4 : -w * hypTrace ν (fun i j => hess e r y (e i y) (e j y)) ≤
      -w * ((((m + 1 : ℕ) : ℝ) - t) / ρ - C * ρ) :=
    mul_le_mul_of_nonpos_left hhess (by linarith)
  have h5 : l ≤ ((m + 1 : ℕ) : ℝ) / ρ := by rwa [le_div_iff₀ hρ]
  have h6 : l * (1 - t) ≤ ((m + 1 : ℕ) : ℝ) / ρ * (1 - t) :=
    mul_le_mul_of_nonneg_right h5 (by linarith)
  have h7 : -w * ((((m + 1 : ℕ) : ℝ) - t) / ρ - C * ρ) + w * (m / ρ - l) * t =
      w * (-(((m + 1 : ℕ) : ℝ) / ρ * (1 - t)) - l * t + C * ρ) := by
    push_cast
    field_simp
    ring
  have h8 : w * (-(((m + 1 : ℕ) : ℝ) / ρ * (1 - t)) - l * t + C * ρ) ≤ w * (-l + C * ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) hw0.le
  linarith

end FreeBoundaryYau
