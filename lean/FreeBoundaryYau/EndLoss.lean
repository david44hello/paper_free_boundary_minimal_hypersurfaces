-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# No mass is lost on the ends

The estimates of the divergence in the proof of Lemma 4.9.  The numbers are the coefficients in the
vertical divergence identity: `d` is the divergence of `∂_s`, `z` the length of the projection of
`∂_s` to the plane, `k = ⟨∇_v ∂_s, v⟩`, `k' = ⟨∇_{∂_s} ∂_s, v⟩`, `q = ds(v)`, `φ` the vertical
derivative of the conformal factor, and `F` is the exponential weight with `F' = - D F`.
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

/-- **The inner strip and Stage 1.**  Under the bounds below for the coefficients the exponential weight absorbs
the mixed terms, and the expression for the divergence is at most `- (c / 4) F`. -/
theorem divergence_le_of_weight {n : ℕ} {c D F K C₀ e₁ e₂ d z k k' q φ : ℝ} (hc : 0 < c)
    (hF : 0 ≤ F) (hz : 0 ≤ z) (hz' : z ≤ 1) (hD : K + 4 * C₀ ^ 2 / c ≤ D) (hD0 : 0 ≤ D)
    (hd : d ≤ -(3 / 4) * c + e₁) (hk : |k| ≤ K) (hk' : |k'| ≤ C₀) (hq : D * |q| ≤ e₂)
    (hφ : n * |φ| ≤ c / 4) (he : e₁ + e₂ ≤ c / 8) :
    F * d + (-D * F - F * k) * z ^ 2 - -D * F * (z * √(1 - z ^ 2)) * q
      - F * (z * √(1 - z ^ 2)) * k' + n * (F * φ) ≤ -(c / 4) * F := by
  have hs : √(1 - z ^ 2) ≤ 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg z))
  have ht0 : 0 ≤ z * √(1 - z ^ 2) :=
    mul_nonneg hz (Real.sqrt_nonneg _)
  have ht : z * √(1 - z ^ 2) ≤ z :=
    mul_le_of_le_one_right hz hs
  have hC₀ : 0 ≤ C₀ := (abs_nonneg k').trans hk'
  have hcoef : 4 * C₀ ^ 2 ≤ (D + k) * c := by
    have hdk : 4 * C₀ ^ 2 / c ≤ D - K := by
      linarith only [hD]
    have hkk : -k ≤ K := (neg_le_abs k).trans hk
    calc
      4 * C₀ ^ 2 ≤ (D - K) * c := (div_le_iff₀ hc).mp hdk
      _ ≤ (D + k) * c :=
        mul_le_mul_of_nonneg_right (by linarith only [hkk]) hc.le
  have hy : (-D - k) * z ^ 2 + C₀ * z ≤ c / 8 := by
    refine le_of_mul_le_mul_right ?_ hc
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg z),
      sq_nonneg (c - 4 * C₀ * z), sq_nonneg (C₀ * z)]
  have hq' : D * (z * √(1 - z ^ 2)) * q ≤ e₂ := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hD0) hq
    calc
      z * √(1 - z ^ 2) * q ≤ z * √(1 - z ^ 2) * |q| :=
        mul_le_mul_of_nonneg_left (le_abs_self q) ht0
      _ ≤ |q| := mul_le_of_le_one_left (abs_nonneg q) (ht.trans hz')
  have hk'' : -(z * √(1 - z ^ 2) * k') ≤ C₀ * z := by
    rw [← mul_neg, mul_comm C₀ z]
    calc
      z * √(1 - z ^ 2) * -k' ≤ z * √(1 - z ^ 2) * C₀ :=
        mul_le_mul_of_nonneg_left ((neg_le_abs k').trans hk') ht0
      _ ≤ z * C₀ := mul_le_mul_of_nonneg_right ht hC₀
  have hφ' : (n : ℝ) * φ ≤ c / 4 :=
    (mul_le_mul_of_nonneg_left (le_abs_self φ) (Nat.cast_nonneg n)).trans hφ
  calc
    _ = (d + (-D - k) * z ^ 2 + D * (z * √(1 - z ^ 2)) * q
          - (z * √(1 - z ^ 2)) * k' + n * φ) * F := by ring
    _ ≤ -(c / 4) * F := by
      apply mul_le_mul_of_nonneg_right _ hF
      linarith only [hd, hy, hq', hk'', hφ', he]

/-- **Stage 2 and the warped tail.**  The divergence there is `- ψ' (n - z²) F`.  If `ψ' ≥ κ ≥ 0`, `F ≥ 0`,
`0 ≤ z ≤ 1` and `n ≥ 1`, this expression is at most `- κ (n - 1) F`. -/
theorem divergence_le_of_warped {n : ℕ} {κ ψ' F z : ℝ} (hκ : 0 ≤ κ) (hψ : κ ≤ ψ') (hF : 0 ≤ F)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hn : 1 ≤ n) :
    -(ψ' * (n - z ^ 2)) * F ≤ -(κ * (n - 1)) * F := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hz2 : z ^ 2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hz hz').trans hz'
  apply mul_le_mul_of_nonneg_right _ hF
  apply neg_le_neg
  exact mul_le_mul hψ (sub_le_sub_left hz2 (n : ℝ))
    (sub_nonneg.mpr hn') (hκ.trans hψ)

private theorem integral_le_of_indicator_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ} {a : ℝ} (hf : Integrable f μ)
    (hin : ∀ x ∈ s, f x ≤ a) (hout : ∀ x ∉ s, f x ≤ 0) :
    (∫ x, f x ∂μ) ≤ (μ s).toReal * a := by
  calc
    _ ≤ ∫ x, s.indicator (fun _ => a) x ∂μ := by
      refine integral_mono hf ((integrable_const a).indicator hs) ?_
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        exact hin x hx
      · rw [Set.indicator_of_notMem hx]
        exact hout x hx
    _ = (μ s).toReal * a := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul] <;> rfl

/-- **The mass estimate.**  Let `μ` be the mass measure of the limit, `ξ ≥ 0` the cutoff that is one on
`Q`, `b ≤ - κ` with `κ ≥ 0` the divergence without the derivative of the cutoff, and `g` the term with this
derivative, which is zero outside `B` and at most `C` on `B`.  Let `ξ b` and `g` be integrable.  If the first variation `∫ (ξ b + g)` is at least
`- e`, then `κ μ(Q) ≤ C μ(B) + e`. -/
theorem mass_le_of_first_variation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {Q B : Set X} (hQ : MeasurableSet Q) (hB : MeasurableSet B) {ξ b g : X → ℝ}
    {κ C e : ℝ} (hξ0 : ∀ x, 0 ≤ ξ x) (hξ : ∀ x ∈ Q, ξ x = 1) (hκ : 0 ≤ κ) (hb : ∀ x, b x ≤ -κ)
    (hg : ∀ x ∈ B, g x ≤ C) (hg0 : ∀ x ∉ B, g x = 0)
    (hint : Integrable (fun x => ξ x * b x) μ) (hint' : Integrable g μ)
    (hfirst : -e ≤ ∫ x, (ξ x * b x + g x) ∂μ) :
    κ * (μ Q).toReal ≤ C * (μ B).toReal + e := by
  have hmain : (∫ x, ξ x * b x ∂μ) ≤ (μ Q).toReal * (-κ) := by
    refine integral_le_of_indicator_bound hQ hint ?_ ?_
    · intro x hx
      change ξ x * b x ≤ -κ
      rw [hξ x hx, one_mul]
      exact hb x
    · intro x _
      exact mul_nonpos_of_nonneg_of_nonpos (hξ0 x)
        ((hb x).trans (neg_nonpos.mpr hκ))
  have herr : (∫ x, g x ∂μ) ≤ (μ B).toReal * C :=
    integral_le_of_indicator_bound hB hint' hg (fun x hx => (hg0 x hx).le)
  rw [integral_add hint hint'] at hfirst
  have h := hfirst.trans (add_le_add hmain herr)
  rw [mul_neg, mul_comm _ κ, mul_comm _ C] at h
  linarith only [h]

end FreeBoundaryYau
