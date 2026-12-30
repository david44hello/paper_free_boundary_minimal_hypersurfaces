-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The tilt of the limiting planes on the short initial interval

Lemma 4.6 from the first variation, and the projection error in the proof of Lemma 4.7.  Here `s` is
the height, and `z` is the length of the projection of `∂_s` to the plane.
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

/-- **The projection error.**  For unit vectors `e` and `ν` the numbers `⟨A e, e⟩` and `⟨A ν, ν⟩` differ by at most `2 z ‖A‖`, where
`z ^ 2 = 1 - ⟨e, ν⟩ ^ 2`.  In finite dimension this is the difference of the traces of `A` over the hyperplanes orthogonal to `e` and `ν`. -/
theorem abs_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) {e ν : E} (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) :
    |inner ℝ (A e) e - inner ℝ (A ν) ν| ≤ 2 * √(1 - inner ℝ e ν ^ 2) * ‖A‖ := by
  have hsq : (‖e + ν‖ * ‖e - ν‖) ^ 2 = 4 * (1 - inner ℝ e ν ^ 2) := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he, hν, real_inner_comm ν e]
    ring
  have hprod : ‖e + ν‖ * ‖e - ν‖ = 2 * √(1 - inner ℝ e ν ^ 2) := by
    calc
      _ = √((‖e + ν‖ * ‖e - ν‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = _ := by
        rw [hsq, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have aux (x y : E) : |inner ℝ (A x) y| ≤ ‖x‖ * ‖y‖ * ‖A‖ := by
    calc
      _ ≤ ‖A x‖ * ‖y‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖x‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg y)
      _ = _ := by ring
  have h₁ := aux (e + ν) (e - ν)
  have h₂ := aux (e - ν) (e + ν)
  rw [hprod, map_add, inner_add_left, inner_sub_right, inner_sub_right, abs_le] at h₁
  rw [mul_comm ‖e - ν‖ ‖e + ν‖, hprod, map_sub, inner_sub_left,
    inner_add_right, inner_add_right, abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma integrable_of_abs_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using hb

private lemma unit_sq_le_one {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : u ^ 2 ≤ 1 := by
  nlinarith [mul_le_mul_of_nonneg_left hu' hu]

private lemma measurable_real_sq {X : Type*} [MeasurableSpace X]
    {z : X → ℝ} (hz : Measurable z) : Measurable (fun x => z x ^ 2) := by
  have heq : (fun x => z x ^ 2) = z * z := by
    funext x
    rw [Pi.mul_apply, sq]
  rw [heq]
  exact hz.mul hz

private lemma integrable_unit_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {z : X → ℝ}
    (hz : Measurable z) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1) :
    Integrable (fun x => z x ^ 2) μ := by
  have hm : Measurable (fun x => z x ^ 2) := measurable_real_sq hz
  refine integrable_of_abs_bound (C := 1) hm (Filter.Eventually.of_forall ?_)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  exact unit_sq_le_one (hz0 x) (hz1 x)

private lemma setIntegral_const_le_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) {C : ℝ} (hC : 0 ≤ C) :
    (∫ _ in S, C ∂μ) ≤ (μ univ).toReal * C := by
  rw [integral_const, smul_eq_mul]
  change ((μ.restrict S) univ).toReal * C ≤ _
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ S))) hC

/-- **The tilt estimate.**  Let `0 ≤ z ≤ 1`, `L ≥ 2 r + 2`, and let `M` be the total mass.  The test field
`F(s) ∂_s` with `F' = 1` for `0 < s < r` and `F' = - r / (L - 1 - r)` for `r < s < L - 1` gives the first
variation `∫ (F' z² + R) = 0`, which is a hypothesis here, with `|R| ≤ a r + η`.  Then `∫ z²` over
`0 < s < r` is at most `M (2 r / L + a r + η)`. -/
theorem tilt_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s z R : X → ℝ}
    (hs : Measurable s) (hz : Measurable z) (hR : Measurable R) (hz0 : ∀ x, 0 ≤ z x)
    (hz1 : ∀ x, z x ≤ 1) {r L a η : ℝ} (hr : 0 < r) (hL : r + 1 + L / 2 ≤ L) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hRle : ∀ x, 0 < s x → s x < L - 1 → |R x| ≤ a * r + η)
    (hfirst : ∫ x in {x | 0 < s x ∧ s x < L - 1},
      ((if s x < r then 1 else -(r / (L - 1 - r))) * z x ^ 2 + R x) ∂μ = 0) :
    ∫ x in {x | 0 < s x ∧ s x < r}, z x ^ 2 ∂μ ≤ (μ univ).toReal * (2 * r / L + a * r + η) := by
  have hLp : 0 < L := by linarith
  have hd : 0 < L - 1 - r := by linarith
  have hrL : r < L - 1 := by linarith
  let q := r / (L - 1 - r)
  let C := 2 * r / L + a * r + η
  have hq0 : 0 ≤ q := div_nonneg hr.le hd.le
  have hq : q ≤ 2 * r / L := by
    unfold q
    rw [div_le_div_iff₀ hd hLp]
    linarith [mul_le_mul_of_nonneg_left hL hr.le]
  have hC : 0 ≤ C := by
    unfold C
    positivity
  let S := {x | 0 < s x ∧ s x < r}
  let T := {x | 0 < s x ∧ s x < L - 1}
  have hpos : MeasurableSet {x | 0 < s x} := measurableSet_lt measurable_const hs
  have hlt (b : ℝ) : MeasurableSet {x | s x < b} := measurableSet_lt hs measurable_const
  have hS : MeasurableSet S := hpos.inter (hlt r)
  have hT : MeasurableSet T := hpos.inter (hlt (L - 1))
  have hST : S ∩ T = S := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.1, lt_trans hx.2 hrL⟩⟩
  let f : X → ℝ := fun x => (if s x < r then 1 else -q) * z x ^ 2 + R x
  have hf : Measurable f := by
    have hi : Measurable (fun x => if s x < r then (1 : ℝ) else -q) :=
      Measurable.ite (hlt r) measurable_const measurable_const
    have hm : Measurable (fun x => z x ^ 2) := measurable_real_sq hz
    exact (hi.mul hm).add hR
  have hpoint (x : X) (hx : x ∈ T) :
      |f x| ≤ 1 + C ∧ S.indicator (fun y => z y ^ 2) x ≤ f x + C := by
    have hRx := abs_le.mp (hRle x hx.1 hx.2)
    have hz2 := unit_sq_le_one (hz0 x) (hz1 x)
    have hqz : q * z x ^ 2 ≤ q := mul_le_of_le_one_right hq0 hz2
    have hqz0 : 0 ≤ q * z x ^ 2 := mul_nonneg hq0 (sq_nonneg _)
    by_cases h : s x < r
    · rw [Set.indicator_of_mem (show x ∈ S from ⟨hx.1, h⟩)]
      simp only [f, C, if_pos h, one_mul, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        linarith only [hRx.1, hRx.2, hq0, hq, hz2, sq_nonneg (z x)]
    · have hxS : x ∉ S := fun hx' => h hx'.2
      rw [Set.indicator_of_notMem hxS]
      simp only [f, C, if_neg h, neg_mul, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        linarith only [hRx.1, hRx.2, hq0, hq, hqz, hqz0]
  have hfi : Integrable f (μ.restrict T) := by
    refine integrable_of_abs_bound (C := 1 + C) hf ?_
    exact (ae_restrict_mem hT).mono fun x hx => (hpoint x hx).1
  have hzi := integrable_unit_sq (μ.restrict T) hz hz0 hz1
  have hzero : ∫ x in T, f x ∂μ = 0 := hfirst
  calc
    _ = ∫ x in T, S.indicator (fun y => z y ^ 2) x ∂μ := by
      rw [integral_indicator hS, Measure.restrict_restrict hS, hST]
    _ ≤ ∫ x in T, (f x + C) ∂μ := by
      refine integral_mono_ae (hzi.indicator hS) (hfi.add (integrable_const C)) ?_
      exact (ae_restrict_mem hT).mono fun x hx => (hpoint x hx).2
    _ = ∫ _ in T, C ∂μ := by
      rw [integral_add hfi (integrable_const C), hzero, zero_add]
    _ ≤ _ := setIntegral_const_le_mass μ T hC

private lemma integral_le_mass_mul_of_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) {z : X → ℝ}
    (hz : Measurable z) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1)
    {t : ℝ} (ht : 0 < t)
    (h : ∫ x in S, z x ^ 2 ∂μ ≤ (μ univ).toReal * t ^ 2) :
    ∫ x in S, z x ∂μ ≤ (μ univ).toReal * t := by
  have hzi : Integrable z (μ.restrict S) := by
    refine integrable_of_abs_bound (C := 1) hz (Filter.Eventually.of_forall ?_)
    intro x
    rw [abs_of_nonneg (hz0 x)]
    exact hz1 x
  have hz2i := integrable_unit_sq (μ.restrict S) hz hz0 hz1
  apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
  calc
    2 * t * (∫ x in S, z x ∂μ) = ∫ x in S, 2 * t * z x ∂μ := by
      rw [integral_const_mul]
    _ ≤ ∫ x in S, (z x ^ 2 + t ^ 2) ∂μ := by
      refine integral_mono (hzi.const_mul (2 * t)) (hz2i.add (integrable_const (t ^ 2))) ?_
      intro x
      change 2 * t * z x ≤ z x ^ 2 + t ^ 2
      nlinarith [sq_nonneg (z x - t)]
    _ ≤ (μ univ).toReal * t ^ 2 + (μ univ).toReal * t ^ 2 := by
      rw [integral_add hz2i (integrable_const (t ^ 2))]
      exact add_le_add h (setIntegral_const_le_mass μ S (sq_nonneg t))
    _ = 2 * t * ((μ univ).toReal * t) := by ring

/-- **The total projection error.**  Let `0 < r ≤ 1` and `0 ≤ z ≤ 1`, let `M` be the total mass, and suppose
the tilt estimate `∫ z² ≤ M (2 r / L + n κ r + η)` over the initial interval, with `L = r ^ (-5 / 4)` and
`κ = r ^ (3 / 2)`.  Then the integral of `z / r` over the initial interval is at most
`M (√(2 + n) r ^ (1 / 8) + √η / r)`. -/
theorem projection_error_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s z : X → ℝ} (hs : Measurable s) (hz : Measurable z) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1)
    {r L κ η : ℝ} {n : ℕ} (hr : 0 < r) (hr1 : r ≤ 1) (hL : L = r ^ (-(5 / 4) : ℝ))
    (hκ : κ = r ^ (3 / 2 : ℝ)) (hη : 0 ≤ η)
    (h : ∫ x in {x | 0 < s x ∧ s x < r}, z x ^ 2 ∂μ ≤
      (μ univ).toReal * (2 * r / L + n * κ * r + η)) :
    r⁻¹ * ∫ x in {x | 0 < s x ∧ s x < r}, z x ∂μ ≤
      (μ univ).toReal * (√(2 + n) * r ^ (1 / 8 : ℝ) + √η / r) := by
  have hrpow : 2 * r / L = 2 * r ^ (9 / 4 : ℝ) := by
    rw [hL, Real.rpow_neg hr.le, div_inv_eq_mul, mul_assoc,
      show (9 / 4 : ℝ) = 1 + 5 / 4 by norm_num, Real.rpow_add hr, Real.rpow_one]
  have hkpow : κ * r ≤ r ^ (9 / 4 : ℝ) := by
    calc
      _ = r ^ ((3 / 2 : ℝ) + 1) := by
        rw [hκ, Real.rpow_add hr, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  let b : ℝ := √(2 + (n : ℝ)) * r ^ (9 / 8 : ℝ)
  have hb : 0 < b := by
    unfold b
    positivity
  have hb2 : b ^ 2 = (2 + (n : ℝ)) * r ^ (9 / 4 : ℝ) := by
    have hp : (r ^ (9 / 8 : ℝ)) ^ 2 = r ^ (9 / 4 : ℝ) := by
      rw [sq, ← Real.rpow_add hr,
        show (9 / 8 : ℝ) + 9 / 8 = 9 / 4 by norm_num]
    unfold b
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 + (n : ℝ)), hp]
  have hcoef : 2 * r / L + n * κ * r + η ≤ (b + √η) ^ 2 := by
    rw [hrpow]
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith only [hb2, Real.sq_sqrt hη, mul_nonneg hb.le (Real.sqrt_nonneg η),
      mul_le_mul_of_nonneg_left hkpow hn]
  have ht : 0 < b + √η := add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg η)
  have hsq : ∫ x in {x | 0 < s x ∧ s x < r}, z x ^ 2 ∂μ ≤
      (μ univ).toReal * (b + √η) ^ 2 :=
    h.trans (mul_le_mul_of_nonneg_left hcoef ENNReal.toReal_nonneg)
  have hint := integral_le_mass_mul_of_sq_le μ {x | 0 < s x ∧ s x < r}
    hz hz0 hz1 ht hsq
  have hscale : r⁻¹ * b = √(2 + (n : ℝ)) * r ^ (1 / 8 : ℝ) := by
    have hp : r ^ (9 / 8 : ℝ) = r * r ^ (1 / 8 : ℝ) := by
      rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num,
        Real.rpow_add hr, Real.rpow_one]
    unfold b
    rw [hp, mul_left_comm r⁻¹, ← mul_assoc r⁻¹ r, inv_mul_cancel₀ hr.ne', one_mul]
  calc
    _ ≤ r⁻¹ * ((μ univ).toReal * (b + √η)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by
      rw [mul_left_comm r⁻¹, mul_add r⁻¹, hscale, div_eq_mul_inv (√η),
        mul_comm r⁻¹ (√η)]

end FreeBoundaryYau
