-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# A perimeter minimizer vanishes near a pinched touching point

The volume argument in the proof of Lemma 2.5(b).  The function `v s` is the volume of the minimizer
in the half ball of radius `s` around the touching point.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace FreeBoundaryYau

private theorem difference_quotient_bound {f : ℝ → ℝ} {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) (hflat : ∀ x, s ≤ x → f x = f s) :
    (∫⁻ x in Ioo 0 s, ENNReal.ofReal ((f (x + r) - f x) / r)) ≤
      ENNReal.ofReal (f s) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable f volume x y :=
    fun _ _ => hf.intervalIntegrable
  have hshift : Monotone (fun x : ℝ => f (x + r)) :=
    fun _ _ h => hf (add_le_add h le_rfl)
  have hi' : IntervalIntegrable (fun x => f (x + r)) volume 0 s :=
    hshift.intervalIntegrable
  have hint : Integrable (fun x => (f (x + r) - f x) / r)
      (volume.restrict (Ioc 0 s)) := by
    have h₁ : Integrable (fun x => f (x + r)) (volume.restrict (Ioc 0 s)) :=
      hi'.1
    have h₂ : Integrable f (volume.restrict (Ioc 0 s)) :=
      (hi 0 s).1
    exact (h₁.sub h₂).div_const r
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioc 0 s)),
      0 ≤ (f (x + r) - f x) / r :=
    Eventually.of_forall fun x =>
      div_nonneg (sub_nonneg.mpr (hf (le_add_of_nonneg_right hr.le))) hr.le
  have hleft : 0 ≤ ∫ x in (0 : ℝ)..r, f x :=
    intervalIntegral.integral_nonneg hr.le (fun x _ => hn x)
  have hright : (∫ x in s..s + r, f x) = r * f s := by
    calc
      _ = ∫ _x in s..s + r, f s := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (le_add_of_nonneg_right hr.le)]
        intro x hx
        exact hflat x hx.1
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 r) (hi r (s + r))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 s) (hi s (s + r))
  calc
    _ ≤ ∫⁻ x in Ioc 0 s, ENNReal.ofReal ((f (x + r) - f x) / r) :=
      lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl
    _ = ENNReal.ofReal (∫ x in Ioc 0 s, (f (x + r) - f x) / r) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (f s) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_div,
        intervalIntegral.integral_sub hi' (hi 0 s),
        intervalIntegral.integral_comp_add_right, zero_add, div_le_iff₀ hr]
      linarith only [hleft, hright, h₁, h₂]

private theorem lower_of_ae_deriv_global {f : ℝ → ℝ} {s k : ℝ}
    (hs : 0 < s) (hk : 0 ≤ k) (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) (hflat : ∀ x, s ≤ x → f x = f s)
    (hd : ∀ᵐ x ∂(volume.restrict (Ioo 0 s)),
      ∃ d : ℝ, k ≤ d ∧ HasDerivAt f d x) :
    k * s ≤ f s := by
  let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hδ : ∀ i, 0 < δ i := by
    intro i
    dsimp [δ]
    positivity
  have hδlim : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun i => (hδ i).ne')⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let Q : ℕ → ℝ → ℝ≥0∞ :=
    fun i x => ENNReal.ofReal ((f (x + δ i) - f x) / δ i)
  have hmeas : ∀ i, Measurable (Q i) := by
    intro i
    have hshift : Monotone (fun x : ℝ => f (x + δ i)) :=
      fun _ _ h => hf (add_le_add h le_rfl)
    have hm : Measurable (fun x => (f (x + δ i) - f x) / δ i) :=
      (hshift.measurable.sub hf.measurable).div_const _
    exact ENNReal.continuous_ofReal.measurable.comp hm
  have hpoint : ∀ᵐ x ∂(volume.restrict (Ioo 0 s)),
      ENNReal.ofReal k ≤ liminf (fun i => Q i x) atTop := by
    filter_upwards [hd] with x hx
    obtain ⟨d, hkd, hd'⟩ := hx
    have ht : Tendsto (fun i => (f (x + δ i) - f x) / δ i) atTop (𝓝 d) := by
      simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm]
        using (hasDerivAt_iff_tendsto_slope_zero.mp hd').comp hδlim
    have hq : Tendsto (fun i => Q i x) atTop (𝓝 (ENNReal.ofReal d)) :=
      (ENNReal.continuous_ofReal.tendsto d).comp ht
    rw [hq.liminf_eq]
    exact ENNReal.ofReal_le_ofReal hkd
  have hbound : ∀ i, (∫⁻ x in Ioo 0 s, Q i x) ≤ ENNReal.ofReal (f s) := by
    intro i
    exact difference_quotient_bound hs (hδ i) hf hn hflat
  have hres : ENNReal.ofReal (k * s) ≤ ENNReal.ofReal (f s) := by
    calc
      _ = ∫⁻ _x in Ioo 0 s, ENNReal.ofReal k := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          sub_zero, ENNReal.ofReal_mul hk]
      _ ≤ ∫⁻ x in Ioo 0 s, liminf (fun i => Q i x) atTop :=
        lintegral_mono_ae hpoint
      _ ≤ liminf (fun i => ∫⁻ x in Ioo 0 s, Q i x) atTop :=
        lintegral_liminf_le hmeas
      _ ≤ liminf (fun _i : ℕ => ENNReal.ofReal (f s)) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
      _ = ENNReal.ofReal (f s) := by simp
  exact (ENNReal.ofReal_le_ofReal_iff (hn s)).mp hres

private theorem lower_of_ae_deriv {f : ℝ → ℝ} {s k : ℝ}
    (hs : 0 < s) (hk : 0 ≤ k) (hf : MonotoneOn f (Ioc 0 s))
    (hn : ∀ x ∈ Ioc 0 s, 0 ≤ f x)
    (hd : ∀ᵐ x ∂(volume.restrict (Ioo 0 s)),
      ∃ d : ℝ, k ≤ d ∧ HasDerivAt f d x) :
    k * s ≤ f s := by
  let g : ℝ → ℝ := fun x => if 0 < x then f (min x s) else 0
  have hmem : ∀ {x : ℝ}, 0 < x → min x s ∈ Ioc 0 s :=
    fun {x} hx => ⟨lt_min hx hs, min_le_right _ _⟩
  have hgn : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : 0 < x
    · simp only [g, if_pos hx]
      exact hn _ (hmem hx)
    · simp [g, hx]
  have hgm : Monotone g := by
    intro x y hxy
    by_cases hx : 0 < x
    · have hy := hx.trans_le hxy
      simp only [g, if_pos hx, if_pos hy]
      exact hf (hmem hx) (hmem hy) (min_le_min hxy le_rfl)
    · have he : g x = 0 := by simp [g, hx]
      rw [he]
      exact hgn y
  have heq : ∀ x ∈ Ioc 0 s, g x = f x := by
    intro x hx
    simp [g, hx.1, min_eq_left hx.2]
  have hflat : ∀ x, s ≤ x → g x = g s := by
    intro x hx
    simp [g, hs.trans_le hx, hs, min_eq_right hx]
  rw [← heq s ⟨hs, le_rfl⟩]
  refine lower_of_ae_deriv_global hs hk hgm hgn hflat ?_
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with x hx hx'
  obtain ⟨d, hkd, hdx⟩ := hx
  refine ⟨d, hkd, hdx.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
  exact heq y ⟨hy.1, hy.2.le⟩

private theorem root_deriv_lower {a b c p q t : ℝ} {v : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hpq : p + q = 1)
    (hv : 0 < v t) (hsmall : c * v t ^ p ≤ a / 2)
    (hiso : a * v t ^ q ≤ b * deriv v t + c * v t) :
    ∃ d : ℝ, a / 2 * p / b ≤ d ∧ HasDerivAt (fun x => v x ^ p) d t := by
  have hq : 0 < v t ^ q := Real.rpow_pos_of_pos hv q
  have hprod : v t ^ p * v t ^ q = v t := by
    rw [← Real.rpow_add hv, hpq, Real.rpow_one]
  have hc : c * v t ≤ a / 2 * v t ^ q := by
    have h := mul_le_mul_of_nonneg_right hsmall hq.le
    rw [mul_assoc, hprod] at h
    exact h
  have hlow : a / 2 * v t ^ q ≤ b * deriv v t := by
    linarith only [hiso, hc]
  have hdiff : DifferentiableAt ℝ v t := by
    by_contra h
    rw [deriv_zero_of_not_differentiableAt h, mul_zero] at hlow
    exact (not_lt_of_ge hlow) (mul_pos (half_pos ha) hq)
  refine ⟨deriv v t * p * v t ^ (p - 1), ?_, ?_⟩
  · rw [show p - 1 = -q by linarith only [hpq],
      Real.rpow_neg hv.le, ← div_eq_mul_inv, div_le_div_iff₀ hb hq]
    linarith only [mul_le_mul_of_nonneg_right hlow hp.le]
  · exact hdiff.hasDerivAt.rpow_const (Or.inl hv.ne')

/-- **Lower volume growth.**  A nondecreasing positive function with
`a v ^ (n / (n + 1)) ≤ b v' + c v` almost everywhere is at least `c₀ s ^ (n + 1)` for small `s`. -/
theorem volume_ge_of_isoperimetric {n : ℕ} {s₀ a b c : ℝ} (hs₀ : 0 < s₀) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) {v : ℝ → ℝ} (hmono : MonotoneOn v (Ioc 0 s₀)) (hpos : ∀ s ∈ Ioc 0 s₀, 0 < v s)
    (hiso : ∀ᵐ s ∂(volume.restrict (Ioo 0 s₀)),
      a * v s ^ ((n : ℝ) / (n + 1)) ≤ b * deriv v s + c * v s) :
    ∃ c₀ s₁, 0 < c₀ ∧ 0 < s₁ ∧ s₁ ≤ s₀ ∧ ∀ s ∈ Ioc 0 s₁, c₀ * s ^ (n + 1) ≤ v s := by
  let p : ℝ := 1 / ((n : ℝ) + 1)
  let q : ℝ := (n : ℝ) / (n + 1)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hp : 0 < p := div_pos zero_lt_one hden
  have hpq : p + q = 1 := by
    dsimp [p, q]
    rw [← add_div, add_comm 1 (n : ℝ), div_self hden.ne']
  let α : ℝ := a / 2 * p / b
  have hα : 0 < α := div_pos (mul_pos (half_pos ha) hp) hb
  let s₁ : ℝ := min s₀ ((a / 2) / (c * α + 1))
  have hca : 0 < c * α + 1 := by positivity
  have hs₁ : 0 < s₁ := lt_min hs₀ (div_pos (half_pos ha) hca)
  have hs₁₀ : s₁ ≤ s₀ := min_le_left _ _
  refine ⟨α ^ (n + 1), s₁, pow_pos hα _, hs₁, hs₁₀, ?_⟩
  intro s hs
  have hss : s ≤ s₀ := hs.2.trans hs₁₀
  have hsub : Ioc 0 s ⊆ Ioc 0 s₀ :=
    fun _ hx => ⟨hx.1, hx.2.trans hss⟩
  have hvs : 0 < v s := hpos s ⟨hs.1, hss⟩
  have hbound : c * (α * s) ≤ a / 2 := by
    have hle : s ≤ (a / 2) / (c * α + 1) :=
      hs.2.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ hca).mp hle
    linarith only [hmul, hs.1]
  let w : ℝ → ℝ := fun x => v x ^ p
  have hwmono : MonotoneOn w (Ioc 0 s) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow (hpos x (hsub hx)).le
      (hmono (hsub hx) (hsub hy) hxy) hp.le
  have hwn : ∀ x ∈ Ioc 0 s, 0 ≤ w x := by
    intro x hx
    exact Real.rpow_nonneg (hpos x (hsub hx)).le _
  have hroot : α * s ≤ w s := by
    by_contra! hbad
    apply not_le_of_gt hbad
    refine lower_of_ae_deriv hs.1 hα.le hwmono hwn ?_
    rw [ae_restrict_iff' measurableSet_Ioo] at hiso ⊢
    filter_upwards [hiso] with t ht
    intro ht'
    have hts : t ∈ Ioc 0 s := ⟨ht'.1, ht'.2.le⟩
    have ht₀ : t ∈ Ioo 0 s₀ := ⟨ht'.1, ht'.2.trans_le hss⟩
    have hwt : w t ≤ α * s :=
      (hwmono hts ⟨hs.1, le_rfl⟩ ht'.2.le).trans hbad.le
    have hsmall : c * v t ^ p ≤ a / 2 :=
      (mul_le_mul_of_nonneg_left hwt hc).trans hbound
    exact root_deriv_lower (v := v) (t := t) (c := c) ha hb hp hpq
      (hpos t (hsub hts)) hsmall (ht ht₀)
  have hpow : (w s) ^ (n + 1) = v s := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hvs.le]
    have hpn : p * ((↑(n + 1) : ℝ)) = 1 := by
      dsimp only [p]
      rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hden.ne']
    rw [hpn, Real.rpow_one]
  calc
    α ^ (n + 1) * s ^ (n + 1) = (α * s) ^ (n + 1) := (mul_pow _ _ _).symm
    _ ≤ (w s) ^ (n + 1) :=
      pow_le_pow_left₀ (mul_nonneg hα.le hs.1.le) hroot _
    _ = v s := hpow

/-- **The minimizer vanishes near a pinched point.**  Let the volume `v` be nonnegative and nondecreasing with
the isoperimetric inequality `a v ^ (n / (n + 1)) ≤ b v' + c v` almost everywhere, `a, b > 0`, `c ≥ 0`.  If
moreover `v s ≤ C s ^ (n + 2)`, because the pinched side lies below a graph of quadratic height, then `v`
vanishes for some positive radius. -/
theorem volume_eq_zero_of_pinched {n : ℕ} {s₀ a b c C : ℝ} (hs₀ : 0 < s₀) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) {v : ℝ → ℝ} (hmono : MonotoneOn v (Ioc 0 s₀)) (hnonneg : ∀ s ∈ Ioc 0 s₀, 0 ≤ v s)
    (hiso : ∀ᵐ s ∂(volume.restrict (Ioo 0 s₀)),
      a * v s ^ ((n : ℝ) / (n + 1)) ≤ b * deriv v s + c * v s)
    (hpinch : ∀ s ∈ Ioc 0 s₀, v s ≤ C * s ^ (n + 2)) : ∃ s ∈ Ioc 0 s₀, v s = 0 := by
  by_contra h
  have hpos : ∀ s ∈ Ioc 0 s₀, 0 < v s := by
    intro s hs
    exact lt_of_le_of_ne (hnonneg s hs) (fun he => h ⟨s, hs, he.symm⟩)
  obtain ⟨c₀, s₁, hc₀, hs₁, hs₁₀, hlower⟩ :=
    volume_ge_of_isoperimetric (n := n) hs₀ ha hb hc hmono hpos hiso
  let s : ℝ := min s₁ (c₀ / (|C| + 1))
  have hC : 0 < |C| + 1 := by positivity
  have hs : 0 < s := lt_min hs₁ (div_pos hc₀ hC)
  have hss₁ : s ≤ s₁ := min_le_left _ _
  have hss₀ : s ≤ s₀ := hss₁.trans hs₁₀
  have hsmall : s ≤ c₀ / (|C| + 1) := min_le_right _ _
  have hmul := (le_div_iff₀ hC).mp hsmall
  have hlt : C * s < c₀ := by
    have habs := mul_le_mul_of_nonneg_right (le_abs_self C) hs.le
    linarith only [hmul, habs, hs]
  have hle : c₀ * s ^ (n + 1) ≤ C * s ^ (n + 2) :=
    (hlower s ⟨hs, hss₁⟩).trans (hpinch s ⟨hs, hss₀⟩)
  have hstrict : C * s ^ (n + 2) < c₀ * s ^ (n + 1) := by
    calc
      _ = C * s * s ^ (n + 1) := by
        rw [pow_succ s (n + 1)]
        ring
      _ < _ := mul_lt_mul_of_pos_right hlt (pow_pos hs _)
  exact (not_lt_of_ge hle) hstrict

end FreeBoundaryYau
