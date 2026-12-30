-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Hessian

/-!
# A smooth supersolution below the minimum of two solutions

Step 3 in the proof of Theorem 2.1.  If `w₁` and `w₂` are positive solutions of the Jacobi equation
`Δ w + q w = 0` with `q ≥ 0`, then `(w₁ + w₂ - √((w₁ - w₂)² + δ²)) / 2` is a smooth supersolution.  It
keeps the Neumann condition, and it converges uniformly to `min w₁ w₂` as `δ → 0`.
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

theorem smoothMin_le (δ a b : ℝ) : smoothMin δ a b ≤ min a b := by
  have h1 : |a - b| ≤ √((a - b) ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
  unfold smoothMin
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [min_eq_right h]
    rw [abs_of_nonneg (by linarith)] at h1
    linarith

theorem min_le_smoothMin_add {δ : ℝ} (hδ : 0 ≤ δ) (a b : ℝ) :
    min a b ≤ smoothMin δ a b + δ / 2 := by
  have h1 : √((a - b) ^ 2 + δ ^ 2) ≤ |a - b| + δ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs (a - b), abs_nonneg (a - b), mul_nonneg (abs_nonneg (a - b)) hδ]
  unfold smoothMin
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [min_eq_right h]
    rw [abs_of_nonneg (by linarith)] at h1
    linarith

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The Laplacian is the divergence of the gradient, so it does not depend on the frame. -/
theorem laplacian_eq_divAlong {e : Fin (n + 1) → Field n M} {y : M}
    (he : Orthonormal ℝ fun i => e i y) (u : M → ℝ) :
    laplacian e u y = divAlong (gradField e u) y ⊤ := (divAlong_top he).symm

/-- **The regularized minimum is a supersolution.**  Let `w₁` and `w₂` be smooth solutions of `Δ w + q w = 0`
with a potential `q ≥ 0`.  For `δ > 0` their regularized minimum satisfies `Δ w + q w ≤ 0`, and its derivative
vanishes in every direction in which the derivatives of `w₁` and `w₂` vanish. -/
theorem laplacian_smoothMin_le {e : Fin (n + 1) → Field n M} {V : Set M} (hV : IsOpen V)
    (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y)
    {q w₁ w₂ : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hq : ∀ y ∈ V, 0 ≤ q y)
    (hw₁ : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w₁ y)
    (hw₂ : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w₂ y)
    (h₁ : ∀ y ∈ V, laplacian e w₁ y + q y * w₁ y = 0)
    (h₂ : ∀ y ∈ V, laplacian e w₂ y + q y * w₂ y = 0) {y : M} (hy : y ∈ V) :
    laplacian e (fun z => smoothMin δ (w₁ z) (w₂ z)) y + q y * smoothMin δ (w₁ y) (w₂ y) ≤ 0 ∧
      ∀ v, mvfderiv (𝓡∂ (n + 1)) w₁ y v = 0 → mvfderiv (𝓡∂ (n + 1)) w₂ y v = 0 →
        mvfderiv (𝓡∂ (n + 1)) (fun z => smoothMin δ (w₁ z) (w₂ z)) y v = 0 := by
  -- the function `g t = - √(t² + δ²) / 2` and its derivatives
  set g : ℝ → ℝ := fun t => -√(t ^ 2 + δ ^ 2) / 2 with hg
  set g' : ℝ → ℝ := fun t => -(t / √(t ^ 2 + δ ^ 2)) / 2 with hg'
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + δ ^ 2 := fun t => by positivity
  have hsqrt : ∀ t : ℝ, HasDerivAt (fun t => √(t ^ 2 + δ ^ 2)) (t / √(t ^ 2 + δ ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + δ ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).fun_pow 2).add_const (δ ^ 2)
    refine (h1.sqrt (hpos t).ne').congr_deriv ?_
    have := Real.sqrt_pos.2 (hpos t)
    field_simp
  have hgd : ∀ t, HasDerivAt g (g' t) t := fun t => ((hsqrt t).neg.div_const 2)
  have hg'd : ∀ t, HasDerivAt g' (-(δ ^ 2 / (√(t ^ 2 + δ ^ 2) * (t ^ 2 + δ ^ 2))) / 2) t := by
    intro t
    have hs := Real.sqrt_pos.2 (hpos t)
    have hsq := Real.sq_sqrt (hpos t).le
    refine (((hasDerivAt_id t).fun_div (hsqrt t) hs.ne').neg.div_const 2).congr_deriv ?_
    simp only [id]
    congr 2
    rw [hsq]
    field_simp
    rw [hsq]
    ring
  have hg's : ∀ t, ContDiffAt ℝ ∞ g' t := fun t =>
    ((contDiffAt_id.div (((contDiffAt_id.pow 2).add contDiffAt_const).sqrt (hpos t).ne')
      (Real.sqrt_pos.2 (hpos t)).ne').neg.div_const 2)
  have hgs : ∀ t, ContDiffAt ℝ ∞ g t := fun t =>
    ((((contDiffAt_id.pow 2).add contDiffAt_const).sqrt (hpos t).ne').neg.div_const 2)
  -- the functions on the manifold
  set u : M → ℝ := fun z => w₁ z + (-1) * w₂ z with hu
  have hhalf : ∀ (r : ℝ) (w : M → ℝ), (∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w y) →
      ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => r * w z) y := fun r w hw y hy =>
    contMDiffAt_const.mul (hw y hy)
  have hscale : ∀ (r : ℝ) (w : M → ℝ), (∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w y) →
      ∀ v v', hess e (fun z => r * w z) y v v' = r * hess e w y v v' := by
    intro r w hw v v'
    rw [hess_comp (g := fun t => r * t) (g' := fun _ => r) (g'' := 0) hV hesm hw
      (fun z _ => by simpa using (hasDerivAt_id (w z)).const_mul r) hy (heon y hy)
      contDiffAt_const (hasDerivAt_const _ _)]
    ring
  have husm : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u y := fun y hy =>
    (hw₁ y hy).add (hhalf (-1) w₂ hw₂ y hy)
  have hgu : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => g (u z)) y := fun y hy =>
    ContMDiffAt.comp (g := g) y (hgs _).contMDiffAt (husm y hy)
  have hfun : (fun z => smoothMin δ (w₁ z) (w₂ z)) =
      fun z => (1 / 2 * w₁ z + 1 / 2 * w₂ z) + g (u z) := by
    funext z
    simp only [smoothMin, hg, hu]
    have : w₁ z - w₂ z = w₁ z + -1 * w₂ z := by ring
    rw [this]
    ring
  have hsum : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => 1 / 2 * w₁ z + 1 / 2 * w₂ z) y :=
    fun y hy => (hhalf _ w₁ hw₁ y hy).add (hhalf _ w₂ hw₂ y hy)
  have hhessu : ∀ v v', hess e u y v v' = hess e w₁ y v v' - hess e w₂ y v v' := by
    intro v v'
    rw [hu, hess_add hV hesm hw₁ (hhalf (-1) w₂ hw₂) hy, hscale (-1) w₂ hw₂]
    ring
  set G : ℝ := -(δ ^ 2 / (√(u y ^ 2 + δ ^ 2) * (u y ^ 2 + δ ^ 2))) / 2 with hG
  have hGneg : G ≤ 0 := by
    have : 0 ≤ δ ^ 2 / (√(u y ^ 2 + δ ^ 2) * (u y ^ 2 + δ ^ 2)) := by positivity
    rw [hG]
    linarith
  constructor
  · have h3 : laplacian e (fun z => smoothMin δ (w₁ z) (w₂ z)) y =
        1 / 2 * laplacian e w₁ y + 1 / 2 * laplacian e w₂ y
          + g' (u y) * (laplacian e w₁ y - laplacian e w₂ y)
          + G * ∑ i, mvfderiv (𝓡∂ (n + 1)) u y (e i y) ^ 2 := by
      simp only [laplacian, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfun, hess_add hV hesm hsum hgu hy, hess_add hV hesm (hhalf _ w₁ hw₁) (hhalf _ w₂ hw₂) hy,
        hscale _ w₁ hw₁, hscale _ w₂ hw₂,
        hess_comp hV hesm husm (fun z _ => hgd (u z)) hy (heon y hy) (hg's _) (hg'd _), hhessu]
      ring
    have h4 : smoothMin δ (w₁ y) (w₂ y) = 1 / 2 * w₁ y + 1 / 2 * w₂ y + g (u y) :=
      congrFun hfun y
    have hs := Real.sqrt_pos.2 (hpos (u y))
    have hsq := Real.sq_sqrt (hpos (u y)).le
    -- `g u - u g' u = - δ² / (2 √(u² + δ²))`
    have h5 : g (u y) - u y * g' (u y) = -(δ ^ 2 / √(u y ^ 2 + δ ^ 2)) / 2 := by
      simp only [hg, hg']
      field_simp
      rw [hsq]
      ring
    have h6 : u y = w₁ y - w₂ y := by simp only [hu]; ring
    have h7 : laplacian e (fun z => smoothMin δ (w₁ z) (w₂ z)) y
        + q y * smoothMin δ (w₁ y) (w₂ y) = q y * (g (u y) - u y * g' (u y))
          + G * ∑ i, mvfderiv (𝓡∂ (n + 1)) u y (e i y) ^ 2 := by
      rw [h3, h4, h6]
      linear_combination (1 / 2 + g' (w₁ y - w₂ y)) * h₁ y hy
        + (1 / 2 - g' (w₁ y - w₂ y)) * h₂ y hy
    rw [h7, h5]
    have h8 : 0 ≤ q y * (δ ^ 2 / √(u y ^ 2 + δ ^ 2)) := mul_nonneg (hq y hy) (by positivity)
    have h9 : 0 ≤ ∑ i, mvfderiv (𝓡∂ (n + 1)) u y (e i y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h10 : G * ∑ i, mvfderiv (𝓡∂ (n + 1)) u y (e i y) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hGneg h9
    linarith
  · intro v hv₁ hv₂
    have d₁ := (hw₁ y hy).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have d₂ := (hw₂ y hy).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hc : ∀ (r : ℝ) (w : M → ℝ), MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) w y →
        mvfderiv (𝓡∂ (n + 1)) w y v = 0 → mvfderiv (𝓡∂ (n + 1)) (fun z => r * w z) y v = 0 := by
      intro r w hw h0
      rw [mvfderiv_comp_real (g := fun t => r * t) (by fun_prop) hw, h0, mul_zero]
    have hd1 := ((hhalf (1 / 2) w₁ hw₁ y hy).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    have hd2 := ((hhalf (1 / 2) w₂ hw₂ y hy).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    have hd3 := ((hhalf (-1) w₂ hw₂ y hy).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    have hadd : ∀ a b : M → ℝ, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) a y →
        MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) b y → mvfderiv (𝓡∂ (n + 1)) a y v = 0 →
        mvfderiv (𝓡∂ (n + 1)) b y v = 0 → mvfderiv (𝓡∂ (n + 1)) (fun z => a z + b z) y v = 0 := by
      intro a b ha hb ha0 hb0
      rw [mvfderiv_fun_add ha hb]
      change mvfderiv (𝓡∂ (n + 1)) a y v + mvfderiv (𝓡∂ (n + 1)) b y v = 0
      rw [ha0, hb0, add_zero]
    have hdu : mvfderiv (𝓡∂ (n + 1)) u y v = 0 := hadd _ _ d₁ hd3 hv₁ (hc _ _ d₂ hv₂)
    rw [hfun]
    refine hadd _ _ ((hsum y hy).mdifferentiableAt (by simp))
      ((hgu y hy).mdifferentiableAt (by simp)) (hadd _ _ hd1 hd2 (hc _ _ d₁ hv₁) (hc _ _ d₂ hv₂)) ?_
    rw [mvfderiv_comp_real (hgd _).differentiableAt ((husm y hy).mdifferentiableAt (by simp)), hdu,
      mul_zero]

end FreeBoundaryYau
