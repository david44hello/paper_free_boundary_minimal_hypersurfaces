-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The boundary monotonicity formula from its differential inequality

The integration step in the proof of Theorem 3.3 (Step 4), in Section 3.2 and in the proof of Lemma
4.3.  The function `P` is the mass in the Fermi ball of radius `r`.  It is monotone, and it may jump.
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

/-- The logarithmic form: `log P` is monotone and its derivative is at least `n / r - C`. -/
private theorem le_of_log_deriv {n : ℕ} {r₀ C : ℝ} {P : ℝ → ℝ} (hmono : MonotoneOn P (Ioo 0 r₀))
    (h : ∀ᵐ r ∂(volume.restrict (Ioo 0 r₀)), ((n : ℝ) / r - C) * P r ≤ deriv P r)
    {a b : ℝ} (ha : a ∈ Ioo 0 r₀) (hb : b ∈ Ioo 0 r₀) (hab : a ≤ b) (hPa : 0 < P a) :
    Real.exp (C * a) * (P a / a ^ n) ≤ Real.exp (C * b) * (P b / b ^ n) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hsub : Icc a b ⊆ Ioo 0 r₀ := fun r hr => ⟨ha.1.trans_le hr.1, hr.2.trans_lt hb.2⟩
  have hpos : ∀ r ∈ Icc a b, 0 < P r := fun r hr => hPa.trans_le (hmono ha (hsub hr) hr.1)
  have hmon : MonotoneOn P (Icc a b) := hmono.mono hsub
  have hlog : MonotoneOn (fun r => Real.log (P r)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun r hr s hs hrs => Real.log_le_log (hpos r hr) (hmon hr hs hrs)
  have hle := MonotoneOn.intervalIntegral_deriv_mem_uIcc hlog
  have hint := MonotoneOn.intervalIntegrable_deriv hlog
  -- the lower bound for the derivative
  have hdiff : ∀ᵐ r ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ P r := by
    have h1 := hmon.ae_differentiableWithinAt_of_mem
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1] with r hr hrab
    exact (hr (Ioo_subset_Icc_self hrab)).differentiableAt (Icc_mem_nhds hrab.1 hrab.2)
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioo a b)),
      (n : ℝ) / r - C ≤ deriv (fun r => Real.log (P r)) r := by
    have h2 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub) h
    filter_upwards [hdiff, h2, ae_restrict_mem measurableSet_Ioo] with r hr h3 hrab
    have hP := hpos r (Ioo_subset_Icc_self hrab)
    rw [deriv.log hr hP.ne', le_div_iff₀ hP]
    exact h3
  have hcont : ContinuousOn (fun r : ℝ => (n : ℝ) / r - C) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc a b) => (ha.1.trans_le hr.1).ne').sub
      continuousOn_const
  have hinteg : ∫ r in a..b, ((n : ℝ) / r - C) ≤ ∫ r in a..b, deriv (fun r => Real.log (P r)) r := by
    refine intervalIntegral.integral_mono_ae_restrict hab hcont.intervalIntegrable hint ?_
    rwa [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hval : ∫ r in a..b, ((n : ℝ) / r - C) =
      (n * Real.log b - C * b) - (n * Real.log a - C * a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => n * Real.log r - C * r)
      (fun r hr => ?_) hcont.intervalIntegrable
    rw [uIcc_of_le hab] at hr
    have h4 : HasDerivAt (fun r => n * Real.log r - C * r) (n * r⁻¹ - C * 1) r :=
      ((Real.hasDerivAt_log (ha.1.trans_le hr.1).ne').const_mul (n : ℝ)).fun_sub
        ((hasDerivAt_id' r).const_mul C)
    rwa [mul_one, ← div_eq_mul_inv] at h4
  have hPb : 0 < P b := hpos b (right_mem_Icc.2 hab)
  have hmain : C * a + (Real.log (P a) - n * Real.log a) ≤ C * b + (Real.log (P b) - n * Real.log b) := by
    have h5 : (∫ r in a..b, deriv (fun r => Real.log (P r)) r) ≤ Real.log (P b) - Real.log (P a) := by
      have h6 : 0 ≤ Real.log (P b) - Real.log (P a) :=
        sub_nonneg.2 (Real.log_le_log hPa (hmon (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab))
      have h7 := hle
      rw [uIcc_of_le h6] at h7
      exact h7.2
    linarith [hinteg, hval, h5]
  have hform : ∀ r, 0 < r → 0 < P r → Real.exp (C * r) * (P r / r ^ n) =
      Real.exp (C * r + (Real.log (P r) - n * Real.log r)) := fun r hr hP => by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hP, mul_comm (n : ℝ), ← Real.rpow_def_of_pos hr,
      Real.rpow_natCast]
  rw [hform a ha.1 hPa, hform b hb.1 hPb]
  exact Real.exp_le_exp.2 hmain

/-- A nondecreasing function with `P' ≥ (n / r - C) P` almost everywhere has a nondecreasing weighted
ratio `exp (C r) P(r) / r ^ n`. -/
theorem monotoneOn_exp_mul_div_pow {n : ℕ} {r₀ C : ℝ} {P : ℝ → ℝ} (hmono : MonotoneOn P (Ioo 0 r₀))
    (hnonneg : ∀ r ∈ Ioo 0 r₀, 0 ≤ P r)
    (h : ∀ᵐ r ∂(volume.restrict (Ioo 0 r₀)), ((n : ℝ) / r - C) * P r ≤ deriv P r) :
    MonotoneOn (fun r => Real.exp (C * r) * (P r / r ^ n)) (Ioo 0 r₀) := by
  intro a ha b hb hab
  rcases (hnonneg a ha).eq_or_lt with h0 | h0
  · beta_reduce
    rw [← h0, zero_div, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (hnonneg b hb) (pow_nonneg hb.1.le _))
  · exact le_of_log_deriv hmono h ha hb hab h0

/-- **Boundary monotonicity.**  Let `K, A ≥ 0`, let `P ≥ 0` be nondecreasing on `(0, r₀)` and suppose the inequality
`(n - K s) P ≤ s (1 + K s) P' + A s (1 + K s) P` almost everywhere, which the Fermi radial field gives.  Then
`exp (((n + 1) K + A) s) P(s) / s ^ n` is nondecreasing. -/
theorem monotoneOn_of_fermi_inequality {n : ℕ} {r₀ K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) {P : ℝ → ℝ}
    (hmono : MonotoneOn P (Ioo 0 r₀)) (hnonneg : ∀ r ∈ Ioo 0 r₀, 0 ≤ P r)
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 r₀)),
      ((n : ℝ) - K * s) * P s ≤ s * (1 + K * s) * deriv P s + A * s * (1 + K * s) * P s) :
    MonotoneOn (fun s => Real.exp ((((n : ℝ) + 1) * K + A) * s) * (P s / s ^ n)) (Ioo 0 r₀) := by
  refine monotoneOn_exp_mul_div_pow hmono hnonneg ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with s hs hs0
  have hs1 : 0 < s := hs0.1
  have hKs : 0 ≤ K * s := mul_nonneg hK hs1.le
  have hden : 0 < s * (1 + K * s) := mul_pos hs1 (by linarith)
  have hP := hnonneg s hs0
  have h1 : ((n : ℝ) / s - (((n : ℝ) + 1) * K + A)) * (s * (1 + K * s)) ≤
      ((n : ℝ) - K * s) - A * (s * (1 + K * s)) := by
    have h2 : (n : ℝ) / s * (s * (1 + K * s)) = n * (1 + K * s) := by field_simp
    have h3 : 0 ≤ ((n : ℝ) + 1) * (K * s) ^ 2 := by positivity
    nlinarith [h2, h3]
  refine le_of_mul_le_mul_left ?_ hden
  calc s * (1 + K * s) * (((n : ℝ) / s - (((n : ℝ) + 1) * K + A)) * P s)
      = ((n : ℝ) / s - (((n : ℝ) + 1) * K + A)) * (s * (1 + K * s)) * P s := by ring
    _ ≤ (((n : ℝ) - K * s) - A * (s * (1 + K * s))) * P s := mul_le_mul_of_nonneg_right h1 hP
    _ = ((n : ℝ) - K * s) * P s - A * s * (1 + K * s) * P s := by ring
    _ ≤ s * (1 + K * s) * deriv P s := by linarith

/-- The mass of small Fermi balls is at most a constant times `s ^ n`. -/
theorem mass_le_of_fermi_inequality {n : ℕ} {r₀ K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) {P : ℝ → ℝ}
    (hmono : MonotoneOn P (Ioo 0 r₀)) (hnonneg : ∀ r ∈ Ioo 0 r₀, 0 ≤ P r)
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 r₀)),
      ((n : ℝ) - K * s) * P s ≤ s * (1 + K * s) * deriv P s + A * s * (1 + K * s) * P s)
    {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r < r₀) :
    P s ≤ Real.exp ((((n : ℝ) + 1) * K + A) * r) * (P r / r ^ n) * s ^ n := by
  have hs0 : s ∈ Ioo 0 r₀ := ⟨hs, hsr.trans_lt hr⟩
  have h1 := monotoneOn_of_fermi_inequality hK hA hmono hnonneg h hs0 ⟨hs.trans_le hsr, hr⟩ hsr
  have h2 : (1 : ℝ) ≤ Real.exp ((((n : ℝ) + 1) * K + A) * s) :=
    Real.one_le_exp (mul_nonneg (by positivity) hs.le)
  have h3 : 0 ≤ P s / s ^ n := div_nonneg (hnonneg s hs0) (pow_nonneg hs.le _)
  have h4 : P s / s ^ n ≤ Real.exp ((((n : ℝ) + 1) * K + A) * r) * (P r / r ^ n) :=
    (le_mul_of_one_le_left h3 h2).trans h1
  rwa [div_le_iff₀ (pow_pos hs n)] at h4

/-- **Almost monotonicity of the perimeter** of an almost minimizer at a fixed center, from
`(1 - C₀ r) P ≤ (1 + C₀ r) (r / n) P' + Λ r ^ (n + 1)` and a lower density bound. -/
theorem monotoneOn_of_almost_minimizer {n : ℕ} (hn : 1 ≤ n) {r₀ C₀ Λ c₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (hΛ : 0 ≤ Λ) (hc₁ : 0 < c₁) {P : ℝ → ℝ} (hmono : MonotoneOn P (Ioo 0 r₀))
    (hdens : ∀ r ∈ Ioo 0 r₀, c₁ * r ^ n ≤ P r)
    (h : ∀ᵐ r ∂(volume.restrict (Ioo 0 r₀)),
      (1 - C₀ * r) * P r ≤ (1 + C₀ * r) * (r / n) * deriv P r + Λ * r ^ (n + 1)) :
    MonotoneOn (fun r => Real.exp ((2 * n * C₀ + n * Λ / c₁) * r) * (P r / r ^ n)) (Ioo 0 r₀) := by
  have hP0 : ∀ r ∈ Ioo 0 r₀, 0 ≤ P r := fun r hr =>
    (mul_nonneg hc₁.le (pow_nonneg hr.1.le n)).trans (hdens r hr)
  refine monotoneOn_exp_mul_div_pow hmono hP0 ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hr0
  have hr1 : 0 < r := hr0.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := hP0 r hr0
  have hCr : 0 ≤ C₀ * r := mul_nonneg hC₀ hr1.le
  have hLr : 0 ≤ Λ / c₁ * r := mul_nonneg (div_nonneg hΛ hc₁.le) hr1.le
  have hden : 0 < (1 + C₀ * r) * (r / n) := mul_pos (by linarith) (div_pos hr1 hn0)
  -- the last term is absorbed with the density bound
  have h1 : Λ * r ^ (n + 1) ≤ Λ / c₁ * r * P r := by
    have h2 := mul_le_mul_of_nonneg_left (hdens r hr0) hLr
    have h3 : Λ / c₁ * r * (c₁ * r ^ n) = Λ * r ^ (n + 1) := by field_simp; ring
    linarith
  have h4 : ((n : ℝ) / r - (2 * n * C₀ + n * Λ / c₁)) * ((1 + C₀ * r) * (r / n)) ≤
      1 - C₀ * r - Λ / c₁ * r := by
    have h5 : ((n : ℝ) / r - (2 * n * C₀ + n * Λ / c₁)) * ((1 + C₀ * r) * (r / n)) =
        (1 - 2 * (C₀ * r) - Λ / c₁ * r) * (1 + C₀ * r) := by
      field_simp
      ring
    rw [h5]
    nlinarith [mul_nonneg hCr hCr, mul_nonneg hLr hCr]
  refine le_of_mul_le_mul_left ?_ hden
  calc (1 + C₀ * r) * (r / n) * (((n : ℝ) / r - (2 * n * C₀ + n * Λ / c₁)) * P r)
      = ((n : ℝ) / r - (2 * n * C₀ + n * Λ / c₁)) * ((1 + C₀ * r) * (r / n)) * P r := by ring
    _ ≤ (1 - C₀ * r - Λ / c₁ * r) * P r := mul_le_mul_of_nonneg_right h4 hP
    _ ≤ (1 + C₀ * r) * (r / n) * deriv P r := by linarith

end FreeBoundaryYau
