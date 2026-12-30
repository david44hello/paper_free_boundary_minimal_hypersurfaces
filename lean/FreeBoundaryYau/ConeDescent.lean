-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Stability on a double cover and on the cross-section of a product

Two steps of the dimension reduction in Step 5 of the proof of Theorem 3.3.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FreeBoundaryYau

/-- **Stability on the normal double cover.**  `Q` is the stability form on the double cover, `T` the
action of the deck involution on functions, and `N φ = |φ|`.  What is used: `Q` is symmetric and invariant
under `T`, `Q (N φ, N φ) = Q (φ, φ)`, and `N φ` is invariant if `T φ = - φ`.  If the form is nonnegative on
invariant functions, then it is nonnegative. -/
theorem nonneg_of_nonneg_on_invariant {F : Type*} [AddCommGroup F] [Module ℝ F]
    (Q : LinearMap.BilinForm ℝ F) (hsymm : ∀ u v, Q u v = Q v u) (T : F →ₗ[ℝ] F) (hT : ∀ u, T (T u) = u)
    (hQT : ∀ u v, Q (T u) (T v) = Q u v) (N : F → F) (hN : ∀ u, Q (N u) (N u) = Q u u)
    (hNT : ∀ u, T u = -u → T (N u) = N u) (hinv : ∀ u, T u = u → 0 ≤ Q u u) (u : F) : 0 ≤ Q u u := by
  have he : T (u + T u) = u + T u := by
    rw [map_add, hT, add_comm]
  have ho : T (u - T u) = -(u - T u) := by
    rw [map_sub, hT, neg_sub]
  have heQ := hinv (u + T u) he
  have hoQ := hinv (N (u - T u)) (hNT (u - T u) ho)
  rw [hN] at hoQ
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hQT] at heQ hoQ
  rw [hsymm (T u) u] at heQ hoQ
  linarith only [heQ, hoQ]

private lemma nonneg_factor {a b : ℝ} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  exact le_of_not_gt fun hb => (mul_neg_of_pos_of_neg ha hb).not_ge hab

private lemma nonneg_of_inverse_square {A B : ℝ}
    (h : ∀ R : ℝ, 0 < R → 0 ≤ R⁻¹ ^ 2 * A + B) : 0 ≤ B := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have ht : Tendsto (fun R : ℝ => R⁻¹ ^ 2 * A + B) atTop
      (𝓝 ((0 : ℝ) ^ 2 * A + B)) :=
    ((hi.pow 2).mul_const A).add_const B
  have hlim : 0 ≤ (0 : ℝ) ^ 2 * A + B :=
    ge_of_tendsto ht ((eventually_gt_atTop (0 : ℝ)).mono h)
  simpa using hlim

private lemma euclidean_integral_scale {d : ℕ} (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      (∫ y, f (R⁻¹ • y)) = c * ∫ y, f y := by
  refine ⟨|R| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)),
    pow_pos (abs_pos.mpr hR.ne') _, ?_⟩
  intro f
  rw [Measure.integral_comp_inv_smul] <;>
    simp [smul_eq_mul, abs_pow, Real.norm_eq_abs, abs_of_pos hR, hR.ne']

private lemma integrable_comp_of_integral_scale {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {T : X → X} {c : ℝ} (hc : 0 < c)
    (hscale : ∀ f : X → ℝ, (∫ x, f (T x) ∂ν) = c * ∫ x, f x ∂ν)
    {P : X → ℝ} (hP : Integrable P ν) (hP0 : 0 < ∫ x, P x ∂ν)
    {H : X → ℝ} (hH : Integrable H ν) :
    Integrable (fun x => H (T x)) ν := by
  have hne : ∀ f : X → ℝ, (∫ x, f x ∂ν) ≠ 0 →
      Integrable (fun x => f (T x)) ν := by
    intro f hf
    by_contra hbad
    exact (mul_ne_zero hc.ne' hf) ((hscale f).symm.trans (integral_undef hbad))
  by_cases hzero : (∫ x, H x ∂ν) = 0
  · have hsum := hne (fun x => H x + P x) (by
      rw [integral_add hH hP, hzero, zero_add]
      exact hP0.ne')
    have hsub := hsum.sub (hne P hP0.ne')
    change Integrable (fun x => H (T x) + P (T x) - P (T x)) ν at hsub
    simpa only [add_sub_cancel_right] using hsub
  · exact hne H hzero

private lemma nonneg_of_separated_integral
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {ν : Measure X} {μ : Measure S} [SFinite ν] [SFinite μ]
    {a b : X → ℝ} {f g : S → ℝ}
    (ha : Integrable a ν) (hf : Integrable f μ)
    (hb : Integrable b ν) (hg : Integrable g μ)
    (h : 0 ≤ ∫ p : X × S, (a p.1 * f p.2 + b p.1 * g p.2) ∂(ν.prod μ)) :
    0 ≤ (∫ x, a x ∂ν) * (∫ w, f w ∂μ) +
      (∫ x, b x ∂ν) * (∫ w, g w ∂μ) := by
  rw [integral_add (ha.mul_prod hf) (hb.mul_prod hg),
    integral_prod_mul, integral_prod_mul] at h
  exact h

/-- **Stability of the cross-section.**  If the second variation of `ℝ ^ d × Σ₀` is nonnegative on the
functions `ψ (y / R) φ (w)` for all `R > 0`, where `∫ ψ² > 0`, then the second variation of `Σ₀` is nonnegative
on `φ`.  Here `G` is the squared length of the gradient of `φ`, `H` that of `ψ`, and `q` the potential, and the
integrals of these terms converge. -/
theorem nonneg_of_product {d : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    {φ G q : S → ℝ} (hφ : Integrable (fun w => φ w ^ 2) μ) (hG : Integrable G μ)
    (hq : Integrable (fun w => q w * φ w ^ 2) μ) {ψ H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Integrable fun y => ψ y ^ 2) (hψ0 : 0 < ∫ y, ψ y ^ 2) (hH : Integrable H)
    (hstable : ∀ R : ℝ, 0 < R → 0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × S,
      (R⁻¹ ^ 2 * H (R⁻¹ • p.1) * φ p.2 ^ 2 + ψ (R⁻¹ • p.1) ^ 2 * G p.2 -
        q p.2 * (ψ (R⁻¹ • p.1) * φ p.2) ^ 2) ∂(volume.prod μ)) :
    0 ≤ ∫ w, (G w - q w * φ w ^ 2) ∂μ := by
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ψ y ^ 2
  let W : S → ℝ := fun w => G w - q w * φ w ^ 2
  have hP : Integrable P := hψ
  have hP0 : 0 < ∫ y, P y := hψ0
  have hW : Integrable W μ := hG.sub hq
  change 0 ≤ ∫ w, W w ∂μ
  apply nonneg_factor hP0
  apply nonneg_of_inverse_square (A := (∫ y, H y) * (∫ w, φ w ^ 2 ∂μ))
  intro R hR
  obtain ⟨c, hc, hs⟩ := euclidean_integral_scale (d := d) R hR
  have hcomp : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Integrable f →
      Integrable (fun y => f (R⁻¹ • y)) := by
    intro f hf
    exact integrable_comp_of_integral_scale (ν := volume)
      (T := fun y : EuclideanSpace ℝ (Fin d) => R⁻¹ • y) hc hs hP hP0 hf
  have hHR := hcomp H hH
  have hPR := hcomp P hP
  have hsep : 0 ≤ (∫ y, R⁻¹ ^ 2 * H (R⁻¹ • y)) * (∫ w, φ w ^ 2 ∂μ) +
      (∫ y, P (R⁻¹ • y)) * (∫ w, W w ∂μ) := by
    refine nonneg_of_separated_integral (hHR.const_mul (R⁻¹ ^ 2)) hφ hPR hW ?_
    refine le_trans (hstable R hR) (le_of_eq ?_)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    dsimp [P, W]
    ring
  rw [integral_const_mul, hs H, hs P] at hsep
  apply nonneg_factor hc
  exact le_trans hsep (le_of_eq (by ring))

end FreeBoundaryYau
