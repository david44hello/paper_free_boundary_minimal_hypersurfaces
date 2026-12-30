-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.HalfVolume
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The areas of the slices and the perimeter

Lower estimate of Proposition 5.2: testing with vertical fields `φ(s) ∂_s` bounds the variation of the
slice areas by the perimeter.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace FreeBoundaryYau

private theorem step_facts (ψ : ContDiffBump (0 : ℝ)) :
    let F : ℝ → ℝ := fun s => ∫ u in Iic s, ψ.normed volume u
    ContDiff ℝ ∞ F ∧ (∀ s, HasDerivAt F (ψ.normed volume s) s) ∧ (∀ s, 0 ≤ F s ∧ F s ≤ 1) ∧
      (∀ s ≤ -ψ.rOut, F s = 0) ∧ ∀ s, ψ.rOut ≤ s → F s = 1 := by
  intro F
  have hcont : Continuous (ψ.normed volume) := ψ.continuous_normed
  have hint : Integrable (ψ.normed (volume : Measure ℝ)) := ψ.integrable_normed
  have hzero : ∀ u : ℝ, ψ.rOut ≤ |u| → ψ.normed volume u = 0 := by
    intro u hu
    by_contra h
    have hmem : u ∈ Function.support (ψ.normed (volume : Measure ℝ)) := h
    rw [ψ.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith
  have hder : ∀ s, HasDerivAt F (ψ.normed volume s) s := by
    intro s
    have h1 : F = fun s => F 0 + ∫ u in (0 : ℝ)..s, ψ.normed volume u := by
      funext r
      have := intervalIntegral.integral_Iic_sub_Iic (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := r)
        hint.integrableOn hint.integrableOn
      simp only [F]
      linarith
    rw [h1]
    exact ((hcont.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  have hderiv : deriv F = ψ.normed volume := funext fun s => (hder s).deriv
  refine ⟨?_, hder, fun s => ⟨?_, ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hder s).differentiableAt, ?_⟩
    rw [hderiv]
    exact ψ.contDiff_normed
  · exact setIntegral_nonneg measurableSet_Iic fun u _ => ψ.nonneg_normed u
  · calc F s ≤ ∫ u, ψ.normed volume u :=
          setIntegral_le_integral hint (Eventually.of_forall fun u => ψ.nonneg_normed u)
      _ = 1 := ψ.integral_normed
  · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => hzero u ?_
    have hu' : u ≤ s := hu
    have hpos := ψ.rOut_pos
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have : F s = ∫ u, ψ.normed volume u := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hzero u ?_
      have hu' : s < u := not_le.1 hu
      have hpos := ψ.rOut_pos
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [this, ψ.integral_normed]

private theorem averages_le {a : ℝ → ℝ} {T P : ℝ} (ha : IntegrableOn a (Ioo 0 T))
    (hP : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∀ s, |φ s| ≤ 1) → ∫ s in Ioo 0 T, deriv φ s * a s ≤ P) (ψ : ContDiffBump (0 : ℝ)) {x y : ℝ}
    (hx : 0 < x - ψ.rOut ∧ x + ψ.rOut < T) (hy : 0 < y - ψ.rOut ∧ y + ψ.rOut < T) :
    (∫ s, ψ.normed volume (s - x) * (Ioo 0 T).indicator a s) -
      (∫ s, ψ.normed volume (s - y) * (Ioo 0 T).indicator a s) ≤ P := by
  obtain ⟨hsm, hder, h01, hlow, hhigh⟩ := step_facts ψ
  set F : ℝ → ℝ := fun s => ∫ u in Iic s, ψ.normed volume u with hF
  let φ : ℝ → ℝ := fun s => F (s - x) - F (s - y)
  have hφ : ContDiff ℝ ∞ φ :=
    (hsm.comp (contDiff_id.sub contDiff_const)).sub (hsm.comp (contDiff_id.sub contDiff_const))
  have hφ' : ∀ s, deriv φ s = ψ.normed volume (s - x) - ψ.normed volume (s - y) := by
    intro s
    exact (((hder (s - x)).comp_sub_const s x).sub ((hder (s - y)).comp_sub_const s y)).deriv
  have hsupp : Function.support φ ⊆ Icc (min x y - ψ.rOut) (max x y + ψ.rOut) := by
    intro s hs
    by_contra hne
    apply hs
    rcases not_and_or.1 hne with h | h
    · have h' := not_le.1 h
      have h1 := min_le_left x y
      have h2 := min_le_right x y
      simp only [φ]
      rw [hlow (s - x) (by linarith), hlow (s - y) (by linarith), sub_zero]
    · have h' := not_le.1 h
      have h1 := le_max_left x y
      have h2 := le_max_right x y
      simp only [φ]
      rw [hhigh (s - x) (by linarith), hhigh (s - y) (by linarith), sub_self]
  have htsupp : tsupport φ ⊆ Icc (min x y - ψ.rOut) (max x y + ψ.rOut) :=
    closure_minimal hsupp isClosed_Icc
  have hcomp : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) htsupp
  have hin : tsupport φ ⊆ Ioo 0 T := by
    refine htsupp.trans fun s hs => ⟨?_, ?_⟩
    · have : 0 < min x y - ψ.rOut := by
        rcases min_choice x y with h | h <;> rw [h] <;> [exact hx.1; exact hy.1]
      exact this.trans_le hs.1
    · have : max x y + ψ.rOut < T := by
        rcases max_choice x y with h | h <;> rw [h] <;> [exact hx.2; exact hy.2]
      exact hs.2.trans_lt this
  have hbd : ∀ s, |φ s| ≤ 1 := by
    intro s
    have h1 := h01 (s - x)
    have h2 := h01 (s - y)
    rw [abs_le]
    constructor <;> simp only [φ] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hg : Integrable ((Ioo 0 T).indicator a) := (integrable_indicator_iff measurableSet_Ioo).2 ha
  have hprod : ∀ z : ℝ, Integrable fun s => ψ.normed volume (s - z) * (Ioo 0 T).indicator a s := by
    intro z
    have hc : HasCompactSupport fun s => ψ.normed (volume : Measure ℝ) (s - z) :=
      ψ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight z)
    have hcc : Continuous fun s => ψ.normed (volume : Measure ℝ) (s - z) :=
      ψ.continuous_normed.comp (continuous_id.sub continuous_const)
    simpa [smul_eq_mul] using hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hcc hc
  have key := hP φ hφ hcomp hin hbd
  have heq : ∫ s in Ioo 0 T, deriv φ s * a s =
      (∫ s, ψ.normed volume (s - x) * (Ioo 0 T).indicator a s) -
        ∫ s, ψ.normed volume (s - y) * (Ioo 0 T).indicator a s := by
    rw [← integral_sub (hprod x) (hprod y), ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioo 0 T
    · simp only [indicator_of_mem hs, hφ' s]
      ring
    · simp only [indicator_of_notMem hs]
      ring
  exact heq ▸ key

/-- **The variation of the slice areas.**  Let `a` be integrable on `(0, T)` and suppose `∫ φ' a ≤ P` for all
smooth functions `φ` with compact support in `(0, T)` and `|φ| ≤ 1`.  Then the values of `a` at almost all pairs
of heights differ by at most `P`. -/
theorem abs_sub_le_of_test {a : ℝ → ℝ} {T P : ℝ} (ha : IntegrableOn a (Ioo 0 T))
    (hP : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∀ s, |φ s| ≤ 1) → ∫ s in Ioo 0 T, deriv φ s * a s ≤ P) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ᵐ s' ∂(volume.restrict (Ioo 0 T)), |a s - a s'| ≤ P := by
  have hg : LocallyIntegrable ((Ioo 0 T).indicator a) (volume : Measure ℝ) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 ha).locallyIntegrable
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := fun k => by positivity
  let ψ : ℕ → ContDiffBump (0 : ℝ) := fun k => ⟨((k : ℝ) + 1)⁻¹, 2 * ((k : ℝ) + 1)⁻¹, hpos k, by linarith [hpos k]⟩
  have hrad : Tendsto (fun k => (ψ k).rOut) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [ψ, one_div] using h
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure ℝ))
    (φ := ψ) (l := atTop) (K := 2) hrad (Eventually.of_forall fun k => le_rfl) hg
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun k => ∫ s, (ψ k).normed volume (s - x) * (Ioo 0 T).indicator a s) atTop
      (𝓝 ((Ioo 0 T).indicator a x)) := by
    filter_upwards [hae] with x hx
    refine hx.congr fun k => ?_
    rw [convolution_eq_swap]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← (ψ k).normed_neg, neg_sub]
  have hnear : ∀ x ∈ Ioo 0 T, ∀ᶠ k in atTop, 0 < x - (ψ k).rOut ∧ x + (ψ k).rOut < T := by
    intro x hx
    have h1 := hrad.eventually_lt_const hx.1
    have h2 := hrad.eventually_lt_const (sub_pos.2 hx.2)
    filter_upwards [h1, h2] with k hk1 hk2
    constructor <;> linarith
  have hone : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T,
      Tendsto (fun k => ∫ s, (ψ k).normed volume (s - x) * (Ioo 0 T).indicator a s) atTop
        (𝓝 ((Ioo 0 T).indicator a x)) →
      Tendsto (fun k => ∫ s, (ψ k).normed volume (s - y) * (Ioo 0 T).indicator a s) atTop
        (𝓝 ((Ioo 0 T).indicator a y)) → a x - a y ≤ P := by
    intro x hx y hy h1 h2
    have h3 := h1.sub h2
    rw [indicator_of_mem hx, indicator_of_mem hy] at h3
    refine le_of_tendsto h3 ?_
    filter_upwards [hnear x hx, hnear y hy] with k hk1 hk2
    exact averages_le ha hP (ψ k) hk1 hk2
  have hlim' := ae_restrict_of_ae (s := Ioo 0 T) hlim
  filter_upwards [hlim', ae_restrict_mem measurableSet_Ioo] with x hx hxT
  filter_upwards [hlim', ae_restrict_mem measurableSet_Ioo] with y hy hyT
  rw [abs_le]
  constructor
  · linarith [hone y hyT x hxT hy hx]
  · exact hone x hxT y hyT hx hy

/-- **Lower bound for the perimeter from test fields.**  Let `A` be the area of the base, `T` the length of the
cylinder and `a s ∈ [0, A]` the area of the slice at height `s` of a set with half of the volume,
`∫ a = A T / 2`.  Suppose that a slice with area between `η` and `A - η`, `0 < η < A / 2`, has perimeter `p s` at
least `c > 0`, that `∫ p ≤ P`, and that `∫ φ' a ≤ P` for all smooth functions `φ` with compact support in `(0, T)`
and `|φ| ≤ 1`, as the vertical fields `φ(s) ∂_s` give.  If `T > A² / (c (A / 2 - η))`, then `P ≥ A - 2 η`. -/
theorem perimeter_ge_of_test {A η c T P : ℝ} (hη : 0 < η) (hηA : η < A / 2) (hc : 0 < c)
    (hT : A ^ 2 / (c * (A / 2 - η)) < T) {a p : ℝ → ℝ} (ha : Measurable a)
    (hp : IntegrableOn p (Icc 0 T)) (ha0 : ∀ s ∈ Icc 0 T, 0 ≤ a s) (haA : ∀ s ∈ Icc 0 T, a s ≤ A)
    (hp0 : ∀ s ∈ Icc 0 T, 0 ≤ p s) (hhalf : ∫ s in Icc 0 T, a s = A * T / 2)
    (hP : ∫ s in Icc 0 T, p s ≤ P)
    (hiso : ∀ s ∈ Icc 0 T, η ≤ a s → a s ≤ A - η → c ≤ p s)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∀ s, |φ s| ≤ 1) → ∫ s in Ioo 0 T, deriv φ s * a s ≤ P) : A - 2 * η ≤ P := by
  have hTpos : 0 < T := lt_of_le_of_lt (div_nonneg (sq_nonneg A) (mul_nonneg hc.le (by linarith))) hT
  have hia : IntegrableOn a (Ioo 0 T) := by
    refine Measure.integrableOn_of_bounded (M := A) (by simp) ha.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := Ioo_subset_Icc_self hs
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 s hs')]
    exact haA s hs'
  refine perimeter_ge_of_half_volume hη hηA hc hT ha hp ha0 haA hp0 hhalf hP hiso ?_
  have h := abs_sub_le_of_test hia htest
  rwa [restrict_Ioo_eq_restrict_Icc] at h

end FreeBoundaryYau
