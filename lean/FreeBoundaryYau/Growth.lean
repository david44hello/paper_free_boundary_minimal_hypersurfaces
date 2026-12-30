-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Volume growth, the step-size bound of Section 3.2, and the slicing bound of Section 5
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace FreeBoundaryYau

private lemma monotone_lower_slope {f : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hf : MonotoneOn f (Icc a b))
    (hd : ∀ᵐ x, x ∈ Ioo a b → k ≤ deriv f x) :
    (b - a) * k ≤ f b - f a := by
  have hab' := hab.le
  have hfu : MonotoneOn f (uIcc a b) := by
    rwa [uIcc_of_le hab']
  have hi : IntervalIntegrable (deriv f) volume a b := by
    apply MonotoneOn.intervalIntegrable_deriv <;> assumption
  have hupper : (∫ x in a..b, deriv f x) ≤ f b - f a := by
    have hinc : 0 ≤ f b - f a := sub_nonneg.mpr
      (hf (left_mem_Icc.mpr hab') (right_mem_Icc.mpr hab') hab')
    first
    | apply MonotoneOn.intervalIntegral_deriv_le <;> assumption
    | have hm : (∫ x in a..b, deriv f x) ∈ uIcc 0 (f b - f a) := by
        apply MonotoneOn.intervalIntegral_deriv_mem_uIcc <;> assumption
      rw [uIcc_of_le hinc] at hm
      exact hm.2
  have hne : ∀ᵐ x : ℝ, x ≠ b := by
    simp [ae_iff]
  have hle : ∀ᵐ x ∂volume.restrict (Ioc a b), k ≤ deriv f x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hd, hne] with x hx hxb hxab
    exact hx ⟨hxab.1, lt_of_le_of_ne hxab.2 hxb⟩
  have hk : IntervalIntegrable (fun _ : ℝ => k) volume a b :=
    intervalIntegrable_const
  calc
    (b - a) * k = ∫ _ in a..b, k := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ x in a..b, deriv f x := by
      rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hab']
      exact integral_mono_ae hk.1 hi.1 hle
    _ ≤ f b - f a := hupper

/-- **Lower volume density.**  Let `C > 0`, and let `v` be nondecreasing on `[0, s₀]` with `v 0 ≥ 0`.  If `v` is
positive on `(0, s₀]` and satisfies the inequality `v ^ (n / (n + 1)) ≤ C v'` almost everywhere, then
`(s / ((n + 1) C)) ^ (n + 1) ≤ v s` on `[0, s₀]`. -/
theorem volume_growth {v : ℝ → ℝ} {s₀ C : ℝ} {n : ℕ} (hC : 0 < C)
    (hmono : MonotoneOn v (Icc 0 s₀)) (h0 : 0 ≤ v 0) (hpos : ∀ s ∈ Ioc 0 s₀, 0 < v s)
    (hineq : ∀ᵐ s, s ∈ Ioo 0 s₀ → v s ^ ((n : ℝ) / (n + 1)) ≤ C * deriv v s) :
    ∀ s ∈ Icc 0 s₀, (s / ((n + 1) * C)) ^ (n + 1) ≤ v s := by
  intro s hs
  rcases hs.1.eq_or_lt with heq | hspos
  · subst s
    simpa using h0
  push_cast at hineq ⊢
  let p : ℝ := 1 / ((n : ℝ) + 1)
  let q : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  let w : ℝ → ℝ := fun x => v x ^ p
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hp : 0 < p := one_div_pos.mpr hn
  have hpq : p - 1 = -q := by
    dsimp only [p, q]
    field_simp
    <;> ring
  have hzero : (0 : ℝ) ∈ Icc 0 s₀ := ⟨le_rfl, hs.1.trans hs.2⟩
  have hwmono : MonotoneOn w (Icc 0 s) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc 0 s₀ := ⟨hx.1, hx.2.trans hs.2⟩
    have hy' : y ∈ Icc 0 s₀ := ⟨hy.1, hy.2.trans hs.2⟩
    have hvx : 0 ≤ v x := h0.trans (hmono hzero hx' hx.1)
    exact Real.rpow_le_rpow hvx (hmono hx' hy' hxy) hp.le
  have hder : ∀ᵐ x, x ∈ Ioo 0 s →
      1 / (((n : ℝ) + 1) * C) ≤ deriv w x := by
    filter_upwards [hineq] with x hx hxs
    have hx₀ : x ∈ Ioo 0 s₀ := ⟨hxs.1, hxs.2.trans_le hs.2⟩
    have hv : 0 < v x := hpos x ⟨hx₀.1, hx₀.2.le⟩
    have hvq : 0 < v x ^ q := Real.rpow_pos_of_pos hv q
    have he : v x ^ q ≤ C * deriv v x := hx hx₀
    have hdv : DifferentiableAt ℝ v x := by
      by_contra hnd
      rw [deriv_zero_of_not_differentiableAt hnd, mul_zero] at he
      exact (not_le_of_gt hvq) he
    have hdiv : v x ^ q / C ≤ deriv v x := (div_le_iff₀' hC).mpr he
    calc
      1 / (((n : ℝ) + 1) * C) =
          v x ^ q / C * (p * (v x ^ q)⁻¹) := by
        dsimp only [p]
        field_simp
        <;> ring
      _ ≤ deriv v x * (p * (v x ^ q)⁻¹) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = deriv w x := by
        dsimp only [w]
        rw [(hdv.hasDerivAt.rpow_const (Or.inl hv.ne')).deriv, hpq,
          Real.rpow_neg hv.le]
        <;> ring
  have hb := monotone_lower_slope hspos hwmono hder
  have hw0 : 0 ≤ w 0 := Real.rpow_nonneg h0 p
  have hsmall : s / (((n : ℝ) + 1) * C) ≤ w s := by
    rw [sub_zero, one_div] at hb
    rw [div_eq_mul_inv]
    exact hb.trans (sub_le_self _ hw0)
  have hvs : 0 < v s := hpos s ⟨hspos, hs.2⟩
  have hpn : p * ((n + 1 : ℕ) : ℝ) = 1 := by
    dsimp only [p]
    rw [Nat.cast_add, Nat.cast_one, one_div, inv_mul_cancel₀ hn.ne']
  calc
    _ ≤ (w s) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hsmall _
    _ = v s := by
      change (v s ^ p) ^ (n + 1) = v s
      rw [← Real.rpow_natCast, ← Real.rpow_mul hvs.le, hpn, Real.rpow_one]

/-- **The step-size bound.**  Let `s₀, c, h > 0` and `R ≥ 0`, and let `v` be nondecreasing on `[0, s₀]` with
`v 0 ≥ 0`.  If `R / (2 h) * v ≤ v'` almost everywhere, `c s ^ (n + 1) ≤ v s` on `[0, s₀]` and
`v s₀ ≤ C₀ s₀ ^ (n + 1)`, then `R s₀ ≤ (2 ^ (n + 3) C₀ / c) h`. -/
theorem step_size_bound {v : ℝ → ℝ} {s₀ c C₀ R h : ℝ} {n : ℕ} (hs₀ : 0 < s₀) (hc : 0 < c)
    (hR : 0 ≤ R) (hh : 0 < h) (hmono : MonotoneOn v (Icc 0 s₀)) (h0 : 0 ≤ v 0)
    (hlow : ∀ s ∈ Icc 0 s₀, c * s ^ (n + 1) ≤ v s) (hupp : v s₀ ≤ C₀ * s₀ ^ (n + 1))
    (hineq : ∀ᵐ s, s ∈ Ioo 0 s₀ → R / (2 * h) * v s ≤ deriv v s) :
    R * s₀ ≤ 2 ^ (n + 3) * C₀ / c * h := by
  have hhalf : s₀ / 2 ∈ Icc 0 s₀ := ⟨by linarith, by linarith⟩
  have hhalf_lt : s₀ / 2 < s₀ := by linarith
  have hm : MonotoneOn v (Icc (s₀ / 2) s₀) := by
    apply hmono.mono
    intro x hx
    exact ⟨hhalf.1.trans hx.1, hx.2⟩
  have hnonneg : 0 ≤ v (s₀ / 2) :=
    h0.trans (hmono ⟨le_rfl, hs₀.le⟩ hhalf hhalf.1)
  have hder : ∀ᵐ x, x ∈ Ioo (s₀ / 2) s₀ →
      R / (2 * h) * (c * (s₀ / 2) ^ (n + 1)) ≤ deriv v x := by
    filter_upwards [hineq] with x hx hxs
    have hx₀ : x ∈ Ioo 0 s₀ := ⟨hhalf.1.trans_lt hxs.1, hxs.2⟩
    have hv : c * (s₀ / 2) ^ (n + 1) ≤ v x :=
      (hlow _ hhalf).trans
        (hmono hhalf ⟨hx₀.1.le, hx₀.2.le⟩ hxs.1.le)
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ R / (2 * h))).trans
      (hx hx₀)
  have hb : (s₀ - s₀ / 2) * (R / (2 * h) * (c * (s₀ / 2) ^ (n + 1))) ≤
      C₀ * s₀ ^ (n + 1) :=
    (monotone_lower_slope hhalf_lt hm hder).trans
      ((sub_le_self _ hnonneg).trans hupp)
  have hfactor : 0 < c * s₀ ^ (n + 1) / (2 ^ (n + 3) * h) := by
    positivity
  apply le_of_mul_le_mul_right _ hfactor
  calc
    _ = (s₀ - s₀ / 2) * (R / (2 * h) * (c * (s₀ / 2) ^ (n + 1))) := by
      rw [div_pow, pow_add (2 : ℝ) (n + 1) 2]
      field_simp
      <;> ring
    _ ≤ C₀ * s₀ ^ (n + 1) := hb
    _ = _ := by
      field_simp
      <;> ring

/-- **The slicing bound in the lower estimate of Proposition 5.2.**  Let `a` be the slice area of a
subset of half volume in a cylinder of length `T` over a base of area `A`.  If the heights with
slice area in `[η, A - η]` have total length at most `L₀`, and `T` is large, then the total variation
of `a` is at least `A - 2 η`. -/
theorem slicing_variation {a : ℝ → ℝ} {A η L₀ T : ℝ} (hη : 0 < η) (hηA : 2 * η < A) (hT : 0 < T)
    (ha : Measurable a) (hrange : ∀ s ∈ Icc 0 T, 0 ≤ a s ∧ a s ≤ A)
    (hhalf : ∫ s in (0 : ℝ)..T, a s = A * T / 2)
    (hmid : volume {s ∈ Icc 0 T | η ≤ a s ∧ a s ≤ A - η} ≤ ENNReal.ofReal L₀) (hL₀ : 0 ≤ L₀)
    (hlarge : L₀ * (A - η) < T * (A / 2 - η)) :
    ENNReal.ofReal (A - 2 * η) ≤ eVariationOn a (Icc 0 T) := by
  let M : Set ℝ := {s ∈ Icc 0 T | η ≤ a s ∧ a s ≤ A - η}
  have hM : MeasurableSet M :=
    measurableSet_Icc.inter
      ((measurableSet_le measurable_const ha).inter
        (measurableSet_le ha measurable_const))
  let g : ℝ → ℝ := M.indicator (fun _ => A - η)
  have hi (b : ℝ) : IntegrableOn (fun _ : ℝ => b) (Ioc 0 T) volume :=
    integrableOn_const (by simp)
  have hai : IntegrableOn a (Ioc 0 T) volume := by
    refine Integrable.mono' (hi A) ha.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hr := hrange x ⟨hx.1.le, hx.2⟩
    change ‖a x‖ ≤ A
    rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hgi : IntegrableOn g (Ioc 0 T) volume :=
    Integrable.indicator (hi (A - η)) hM
  have hconst (b : ℝ) : (∫ _ in Ioc (0 : ℝ) T, b) = T * b := by
    rw [setIntegral_const, smul_eq_mul]
    change (volume (Ioc (0 : ℝ) T)).toReal * b = T * b
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hvol : (volume (Ioc (0 : ℝ) T ∩ M)).toReal ≤ L₀ := by
    have hbound : volume (Ioc (0 : ℝ) T ∩ M) ≤ ENNReal.ofReal L₀ :=
      (measure_mono (show Ioc (0 : ℝ) T ∩ M ⊆ M from fun _ hx => hx.2)).trans hmid
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hL₀)
  have hgb : (∫ x in Ioc (0 : ℝ) T, g x) ≤ L₀ * (A - η) := by
    unfold g
    rw [setIntegral_indicator hM, setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hvol (by linarith)
  rw [intervalIntegral.integral_of_le hT.le] at hhalf
  have hsmall : ∃ s ∈ Icc 0 T, a s < η := by
    by_contra! hn
    have hcomp : (∫ _ in Ioc (0 : ℝ) T, A - η) ≤
        ∫ x in Ioc (0 : ℝ) T, a x + g x := by
      refine integral_mono_ae (hi (A - η)) (hai.add hgi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Icc 0 T := ⟨hx.1.le, hx.2⟩
      change A - η ≤ a x + g x
      by_cases hxm : x ∈ M
      · simp only [g, Set.indicator_of_mem hxm]
        linarith [hn x hx']
      · simp only [g, Set.indicator_of_notMem hxm, add_zero]
        by_contra! hlt
        exact hxm ⟨hx', hn x hx', hlt.le⟩
    rw [hconst, integral_add hai hgi, hhalf] at hcomp
    linarith only [hcomp, hgb, hlarge]
  have hbig : ∃ t ∈ Icc 0 T, A - η < a t := by
    by_contra! hn
    have hcomp : (∫ x in Ioc (0 : ℝ) T, a x) ≤
        ∫ x in Ioc (0 : ℝ) T, η + g x := by
      refine integral_mono_ae hai ((hi η).add hgi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Icc 0 T := ⟨hx.1.le, hx.2⟩
      change a x ≤ η + g x
      by_cases hxm : x ∈ M
      · simp only [g, Set.indicator_of_mem hxm]
        linarith [(hrange x hx').2]
      · simp only [g, Set.indicator_of_notMem hxm, add_zero]
        by_contra! hlt
        exact hxm ⟨hx', hlt.le, hn x hx'⟩
    rw [hhalf, integral_add (hi η) hgi, hconst] at hcomp
    linarith only [hcomp, hgb, hlarge]
  obtain ⟨s, hs, hsa⟩ := hsmall
  obtain ⟨t, ht, hta⟩ := hbig
  have hdist : ENNReal.ofReal (A - 2 * η) ≤ edist (a t) (a s) := by
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (by linarith : A - 2 * η ≤ a t - a s) (le_abs_self _)
  refine hdist.trans ?_
  rcases le_total t s with hts | hst
  · apply eVariationOn.edist_le <;> assumption
  · rw [edist_comm]
    apply eVariationOn.edist_le <;> assumption

end FreeBoundaryYau
