-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The exponential weight at a regular wall

The analytic step of Lemma 4.8(1).  The points of `Ω` are pairs of a point `x` and an `n`-plane `T`, and
`I` is the limit varifold.  The function `v` vanishes on the wall, `z` is the length of the projection
of the field `Z` to `T`, `a = ⟨proj ∇v, Z⟩`, `d = div_T Z` and `c = ⟨proj ∇χ, Z⟩`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace FreeBoundaryYau

private theorem measurable_weight {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → ℝ} (hv : Measurable v) (l : ℝ) :
    Measurable (fun x => Real.exp (-(l * v x))) := by
  exact Real.continuous_exp.measurable.comp (measurable_const.mul hv).neg

private theorem measurable_sq {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun x => f x ^ 2) := by
  simp only [pow_two]
  exact hf.mul hf

private theorem weight_le_one {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    Real.exp (-(l * u)) ≤ 1 := by
  exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hl hu))).trans_eq
    Real.exp_zero

private theorem sq_le_one_of_unit {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 ≤ 1 := by
  nlinarith

private theorem integrable_of_abs_bound {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} [IsFiniteMeasure I] {f : Ω → ℝ}
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    Integrable f I := by
  refine (integrable_const (μ := I) B).mono' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hB x

private theorem weight_integrable {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} [IsFiniteMeasure I] {v : Ω → ℝ}
    (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun x => Real.exp (-(l * v x))) I := by
  refine integrable_of_abs_bound (measurable_weight hv l) 1 (fun x => ?_)
  rw [abs_of_pos (Real.exp_pos _)]
  exact weight_le_one hl (hv0 x)

private theorem energy_integrable {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} [IsFiniteMeasure I] {v z χ : Ω → ℝ}
    (hv : Measurable v) (hz : Measurable z) (hχ : Measurable χ)
    (hv0 : ∀ x, 0 ≤ v x) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun x => χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x))) I := by
  refine integrable_of_abs_bound
    (((measurable_sq hχ).mul (measurable_sq hz)).mul (measurable_weight hv l))
    1 (fun x => ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)))]
  have hχz : χ x ^ 2 * z x ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) (sq_le_one_of_unit (hχ0 x) (hχ1 x))).trans
      (sq_le_one_of_unit (hz0 x) (hz1 x))
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hχz).trans
    (weight_le_one hl (hv0 x))

private theorem weight_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun l : ℝ => Real.exp (-(l * u))) atTop (𝓝 0) := by
  have hn : Tendsto (fun l : ℝ => -(l * u)) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    refine (eventually_ge_atTop (-b / u)).mono fun l hl => ?_
    linarith only [(div_le_iff₀ hu).mp hl]
  exact Real.tendsto_exp_atBot.comp hn

private theorem integral_half_weight_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} [IsFiniteMeasure I] {v : Ω → ℝ}
    (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x) (hvpos : ∀ᵐ x ∂I, 0 < v x) :
    Tendsto (fun l : ℝ => ∫ x, Real.exp (-(l / 2 * v x)) ∂I) atTop (𝓝 0) := by
  have hw : Tendsto (fun l : ℝ => ∫ x, Real.exp (-(l * v x)) ∂I) atTop
      (𝓝 (∫ _x : Ω, (0 : ℝ) ∂I)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : Ω => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun l => (measurable_weight hv l).aestronglyMeasurable
    · refine (eventually_ge_atTop (0 : ℝ)).mono fun l hl => ?_
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact weight_le_one hl (hv0 x)
    · exact hvpos.mono fun x hx => weight_tendsto hx
  rw [integral_zero] at hw
  have hh : Tendsto (fun l : ℝ => l / 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    refine (eventually_ge_atTop (2 * b)).mono fun l hl => ?_
    linarith
  exact hw.comp hh

private theorem weight_estimates {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    Real.exp (-(l * u)) ≤ Real.exp (-(l / 2 * u)) ∧
    l * u * Real.exp (-(l * u)) ≤ 4 * Real.exp (-(l / 2 * u)) ∧
    (l * u) ^ 2 * Real.exp (-(l * u)) ≤ 16 * Real.exp (-(l / 2 * u)) := by
  have ht := mul_nonneg hl hu
  have he : (l * u / 4 + 1) ^ 2 ≤ Real.exp (l * u / 2) := by
    rw [show l * u / 2 = l * u / 4 + l * u / 4 by ring, Real.exp_add, pow_two]
    exact mul_self_le_mul_self (by positivity) (Real.add_one_le_exp _)
  have he' := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(l * u))).le
  rw [← Real.exp_add, show l * u / 2 + -(l * u) = -(l / 2 * u) by ring] at he'
  have hlin : l * u ≤ 4 * (l * u / 4 + 1) ^ 2 := by
    nlinarith [sq_nonneg (l * u)]
  have hsq : (l * u) ^ 2 ≤ 16 * (l * u / 4 + 1) ^ 2 := by
    nlinarith
  refine ⟨Real.exp_le_exp.mpr ?_, ?_, ?_⟩
  · linarith only [ht]
  · linarith only [he',
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(l * u))).le]
  · linarith only [he',
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(l * u))).le]

set_option maxHeartbeats 1000000 in
private theorem absorption_algebra {l v z χ a d c C₀ C₁ G : ℝ}
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hC₁ : 0 ≤ C₁)
    (hlow : 3 / 4 * z ^ 2 - C₀ ^ 2 * v ^ 2 ≤ a)
    (hdiv : |d| ≤ C₁ * (v + z)) (hgrad : |c| ≤ G * z) :
    l ^ 2 * (χ ^ 2 * z ^ 2) + 2 * l * (χ ^ 2 * d + 2 * χ * c) ≤
      2 * C₀ ^ 2 * (l * v) ^ 2 + 2 * C₁ * (l * v) +
        (4 * C₁ ^ 2 + 16 * G ^ 2) + 2 * l ^ 2 * (χ ^ 2 * a) := by
  have ha := mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ 2 * l ^ 2 * χ ^ 2 by positivity)
  have hd := mul_le_mul_of_nonneg_left ((le_abs_self d).trans hdiv)
    (show 0 ≤ 2 * l * χ ^ 2 by positivity)
  have hc := mul_le_mul_of_nonneg_left ((le_abs_self c).trans hgrad)
    (show 0 ≤ 4 * l * χ by positivity)
  have hb := mul_le_mul_of_nonneg_right (sq_le_one_of_unit hχ0 hχ1)
    (show 0 ≤ 2 * C₀ ^ 2 * (l * v) ^ 2 + 2 * C₁ * (l * v) + 4 * C₁ ^ 2
      by positivity)
  linarith only [ha, hd, hc, hb, sq_nonneg (l * χ * z - 4 * C₁ * χ),
    sq_nonneg (l * χ * z - 8 * G)]

set_option maxHeartbeats 1000000 in
private theorem absorption_pointwise {l v z χ a d c C₀ C₁ G : ℝ}
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hC₁ : 0 ≤ C₁)
    (hlow : 3 / 4 * z ^ 2 - C₀ ^ 2 * v ^ 2 ≤ a)
    (hdiv : |d| ≤ C₁ * (v + z)) (hgrad : |c| ≤ G * z) :
    l ^ 2 * (χ ^ 2 * z ^ 2 * Real.exp (-(l * v))) +
        2 * l * (Real.exp (-(l * v)) * (χ ^ 2 * d + 2 * χ * c)) ≤
      (32 * C₀ ^ 2 + 8 * C₁ + 4 * C₁ ^ 2 + 16 * G ^ 2) *
        Real.exp (-(l / 2 * v)) +
      2 * l ^ 2 * (χ ^ 2 * Real.exp (-(l * v)) * a) := by
  obtain ⟨hw, ht, ht2⟩ := weight_estimates hl hv
  have h := mul_le_mul_of_nonneg_right
    (absorption_algebra hl hv hχ0 hχ1 hC₁ hlow hdiv hgrad)
    (Real.exp_pos (-(l * v))).le
  have hw' := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 4 * C₁ ^ 2 + 16 * G ^ 2 by positivity)
  have ht' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2 * C₁ by positivity)
  have ht2' := mul_le_mul_of_nonneg_left ht2
    (show 0 ≤ 2 * C₀ ^ 2 by positivity)
  linarith only [h, hw', ht', ht2']

set_option maxHeartbeats 1000000 in
/-- **Absorption.**  Suppose the first variation identity for the fields `χ² exp(-l v) Z`, `l > 0`, with the
bounds below for its terms, and `v > 0` almost everywhere.  Then `l² ∫ χ² z² exp(-l v) → 0` as `l → ∞`. -/
theorem tendsto_sq_mul_integral {Ω : Type*} [MeasurableSpace Ω] {I : Measure Ω} [IsFiniteMeasure I]
    {v z χ a d c : Ω → ℝ} {C₀ C₁ G A V : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G)
    (hv : Measurable v) (hz : Measurable z) (hχ : Measurable χ) (ha : Measurable a)
    (hd : Measurable d) (hc : Measurable c) (hv0 : ∀ x, 0 ≤ v x) (hvV : ∀ x, v x ≤ V)
    (hvpos : ∀ᵐ x ∂I, 0 < v x) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ1 : ∀ x, χ x ≤ 1) (haA : ∀ x, |a x| ≤ A)
    (hlow : ∀ x, 3 / 4 * z x ^ 2 - C₀ ^ 2 * v x ^ 2 ≤ a x) (hdiv : ∀ x, |d x| ≤ C₁ * (v x + z x))
    (hgrad : ∀ x, |c x| ≤ G * z x)
    (hvar : ∀ l : ℝ, 0 < l → l * ∫ x, χ x ^ 2 * Real.exp (-(l * v x)) * a x ∂I =
      ∫ x, Real.exp (-(l * v x)) * (χ x ^ 2 * d x + 2 * χ x * c x) ∂I) :
    Tendsto (fun l : ℝ => l ^ 2 * ∫ x, χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)) ∂I) atTop (𝓝 0) := by
  let K := 32 * C₀ ^ 2 + 8 * C₁ + 4 * C₁ ^ 2 + 16 * G ^ 2
  have hu : Tendsto (fun l : ℝ => K * ∫ x, Real.exp (-(l / 2 * v x)) ∂I)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (integral_half_weight_tendsto hv hv0 hvpos).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · refine Eventually.of_forall fun l => ?_
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun x => by positivity)
  refine (eventually_gt_atTop (0 : ℝ)).mono fun l hl => ?_
  have hE := energy_integrable (I := I) hv hz hχ hv0 hz0 hz1 hχ0 hχ1 hl.le
  have hW := weight_integrable (I := I) hv hv0
    (show 0 ≤ l / 2 by positivity)
  have hA : Integrable (fun x => χ x ^ 2 * Real.exp (-(l * v x)) * a x) I := by
    refine integrable_of_abs_bound
      (((measurable_sq hχ).mul (measurable_weight hv l)).mul ha) A (fun x => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hb : χ x ^ 2 * Real.exp (-(l * v x)) ≤ 1 :=
      (mul_le_of_le_one_left (Real.exp_pos _).le
        (sq_le_one_of_unit (hχ0 x) (hχ1 x))).trans (weight_le_one hl.le (hv0 x))
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (haA x)
  have hR : Integrable
      (fun x => Real.exp (-(l * v x)) * (χ x ^ 2 * d x + 2 * χ x * c x)) I := by
    refine integrable_of_abs_bound
      ((measurable_weight hv l).mul
        (((measurable_sq hχ).mul hd).add ((measurable_const.mul hχ).mul hc)))
      (C₁ * (V + 1) + 2 * G) (fun x => ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one hl.le (hv0 x))).trans ?_
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (sq_le_one_of_unit (hχ0 x) (hχ1 x))).trans ?_
      exact (hdiv x).trans (mul_le_mul_of_nonneg_left (add_le_add (hvV x) (hz1 x)) hC₁)
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (hχ0 x), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 x)).trans
        ((hgrad x).trans (mul_le_of_le_one_right hG (hz1 x)))
  have hI :
      (∫ x, l ^ 2 * (χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x))) +
          2 * l * (Real.exp (-(l * v x)) * (χ x ^ 2 * d x + 2 * χ x * c x)) ∂I) ≤
        ∫ x, K * Real.exp (-(l / 2 * v x)) +
          2 * l ^ 2 * (χ x ^ 2 * Real.exp (-(l * v x)) * a x) ∂I := by
    refine integral_mono
      ((hE.const_mul (l ^ 2)).add (hR.const_mul (2 * l)))
      ((hW.const_mul K).add (hA.const_mul (2 * l ^ 2))) (fun x => ?_)
    exact absorption_pointwise hl.le (hv0 x) (hχ0 x) (hχ1 x) hC₁
      (hlow x) (hdiv x) (hgrad x)
  rw [integral_add (hE.const_mul (l ^ 2)) (hR.const_mul (2 * l)),
      integral_add (hW.const_mul K) (hA.const_mul (2 * l ^ 2))] at hI
  simp only [integral_const_mul] at hI
  rw [← hvar l hl] at hI
  linarith only [hI]

set_option maxHeartbeats 800000 in
private theorem weighted_m_pointwise {l v z χ m C₀ L : ℝ}
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hmL : |m| ≤ L * (z + C₀ * v)) (hsupp : m ≠ 0 → χ = 1) :
    |l * (Real.exp (-(l * v)) * m)| ≤
      L * (l ^ 2 * (χ ^ 2 * z ^ 2 * Real.exp (-(l * v)))) +
        (L + 4 * L * C₀) * Real.exp (-(l / 2 * v)) := by
  by_cases hm : m = 0
  · rw [hm, mul_zero, mul_zero, abs_zero]
    positivity
  rw [hsupp hm, abs_mul, abs_of_nonneg hl, abs_mul, abs_of_pos (Real.exp_pos _)]
  obtain ⟨hw, ht, _⟩ := weight_estimates hl hv
  have hb := mul_le_mul_of_nonneg_left hmL
    (mul_nonneg hl (Real.exp_pos (-(l * v))).le)
  have hs : l * z ≤ (l * z) ^ 2 + 1 := by
    nlinarith [sq_nonneg (l * z - 1 / 2)]
  have hs' := mul_le_mul_of_nonneg_left hs
    (mul_nonneg hL (Real.exp_pos (-(l * v))).le)
  have hw' := mul_le_mul_of_nonneg_left hw hL
  have ht' := mul_le_mul_of_nonneg_left ht (mul_nonneg hL hC₀)
  linarith only [hb, hs', hw', ht']

private theorem integral_one_sub_weight_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} [IsFiniteMeasure I] {v y : Ω → ℝ} {D : ℝ}
    (hv : Measurable v) (hy : Measurable y) (hv0 : ∀ x, 0 ≤ v x)
    (hvpos : ∀ᵐ x ∂I, 0 < v x) (hyD : ∀ x, |y x| ≤ D) :
    Tendsto (fun l : ℝ => ∫ x, (1 - Real.exp (-(l * v x))) * y x ∂I)
      atTop (𝓝 (∫ x, y x ∂I)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω => D) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun l => ?_
    exact ((measurable_const.sub (measurable_weight hv l)).mul hy).aestronglyMeasurable
  · refine (eventually_ge_atTop (0 : ℝ)).mono fun l hl => ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (weight_le_one hl (hv0 x)))]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self _ (Real.exp_pos _).le)).trans (hyD x)
  · refine hvpos.mono fun x hx => ?_
    have h : Tendsto (fun l : ℝ => (1 - Real.exp (-(l * v x))) * y x)
        atTop (𝓝 ((1 - (0 : ℝ)) * y x)) :=
      (tendsto_const_nhds.sub (weight_tendsto hx)).mul tendsto_const_nhds
    simpa only [sub_zero, one_mul] using h

set_option maxHeartbeats 1000000 in
/-- **The first variation passes to the limit.**  Let `v > 0` almost everywhere and `l² ∫ χ² z² exp(-l v) → 0` as
`l → ∞`, as `tendsto_sq_mul_integral` gives.  Let `y = div_T Y` and `m = ⟨proj ∇v, Y⟩` for a field `Y` with
support in `{χ = 1}`, with `|m| ≤ L (z + C₀ v)`.  If the first variation vanishes on the fields
`(1 - exp(-l v)) Y`, `l > 0`, then it vanishes on `Y`. -/
theorem integral_eq_zero_of_weight {Ω : Type*} [MeasurableSpace Ω] {I : Measure Ω}
    [IsFiniteMeasure I] {v z χ y m : Ω → ℝ} {C₀ L D V : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hv : Measurable v) (hz : Measurable z) (hχ : Measurable χ) (hy : Measurable y)
    (hm : Measurable m) (hv0 : ∀ x, 0 ≤ v x) (hvV : ∀ x, v x ≤ V) (hvpos : ∀ᵐ x ∂I, 0 < v x)
    (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hyD : ∀ x, |y x| ≤ D) (hmL : ∀ x, |m x| ≤ L * (z x + C₀ * v x))
    (hsupp : ∀ x, m x ≠ 0 → χ x = 1)
    (hlim : Tendsto (fun l : ℝ => l ^ 2 * ∫ x, χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)) ∂I)
      atTop (𝓝 0))
    (hvar : ∀ l : ℝ, 0 < l → ∫ x, (1 - Real.exp (-(l * v x))) * y x ∂I =
      -(l * ∫ x, Real.exp (-(l * v x)) * m x ∂I)) : ∫ x, y x ∂I = 0 := by
  have hleft := integral_one_sub_weight_tendsto hv hy hv0 hvpos hyD
  have hw := integral_half_weight_tendsto hv hv0 hvpos
  have hu : Tendsto
      (fun l : ℝ =>
        L * (l ^ 2 * ∫ x, χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)) ∂I) +
        (L + 4 * L * C₀) * ∫ x, Real.exp (-(l / 2 * v x)) ∂I)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hlim.const_mul L).add (hw.const_mul (L + 4 * L * C₀))
  have hzero : Tendsto
      (fun l : ℝ => |∫ x, (1 - Real.exp (-(l * v x))) * y x ∂I|)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall fun l => abs_nonneg _
    refine (eventually_gt_atTop (0 : ℝ)).mono fun l hl => ?_
    have hE := energy_integrable (I := I) hv hz hχ hv0 hz0 hz1 hχ0 hχ1 hl.le
    have hW := weight_integrable (I := I) hv hv0
      (show 0 ≤ l / 2 by positivity)
    have hF := (hE.const_mul (l ^ 2)).const_mul L
    have hH := hW.const_mul (L + 4 * L * C₀)
    rw [hvar l hl, abs_neg, ← Real.norm_eq_abs, ← integral_const_mul]
    calc
      _ ≤ ∫ x, L * (l ^ 2 * (χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)))) +
          (L + 4 * L * C₀) * Real.exp (-(l / 2 * v x)) ∂I := by
        refine norm_integral_le_of_norm_le (hF.add hH) ?_
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs]
        exact weighted_m_pointwise hl.le (hv0 x) hC₀ hL (hmL x) (hsupp x)
      _ = _ := by
        rw [integral_add hF hH]
        simp only [integral_const_mul]
  exact abs_eq_zero.mp (tendsto_nhds_unique hleft.abs hzero)

end FreeBoundaryYau
