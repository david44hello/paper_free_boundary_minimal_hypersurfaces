-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Homogeneous measures

The first variation with the radial field gives a homogeneous measure (Step 2 in the proof of Lemma
4.4), and a measure that is conical about two points is invariant under the translations along the
line through them (Step 3).
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology

namespace FreeBoundaryYau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem radial_integral_hasDerivAt (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {t : ℝ} (ht : 1 ≤ t) :
    HasCompactSupport (fun x => f (t • x)) ∧
    Integrable (fun x => f (t • x)) μ ∧
    Integrable (fun x => fderiv ℝ f (t • x) x) μ ∧
    HasDerivAt (fun u : ℝ => ∫ x, f (u • x) ∂μ)
      (∫ x, fderiv ℝ f (t • x) x ∂μ) t := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let F : ℝ → E → ℝ := fun u x => f (u • x)
  let D : ℝ → E → ℝ := fun u x => fderiv ℝ f (u • x) x
  let K : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Icc (0 : ℝ) 2 ×ˢ tsupport f)
  have hmul : Continuous (fun p : ℝ × E => p.1 • p.2) :=
    continuous_fst.smul continuous_snd
  have hcf : IsCompact (tsupport f) := by
    first
    | exact hfc
    | exact hfc.isCompact
  have hK : IsCompact K :=
    (isCompact_Icc.prod hcf).image hmul
  have hout (u : ℝ) (hu : 1 / 2 < u) (x : E) (hx : x ∉ K) :
      F u x = 0 := by
    by_contra hne
    have hu0 : 0 < u := by linarith
    have hi : u⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hu0]
      linarith
    have hy : u • x ∈ tsupport f :=
      subset_closure (show u • x ∈ Function.support f from hne)
    apply hx
    refine ⟨(u⁻¹, u • x), ⟨⟨(inv_pos.mpr hu0).le, hi⟩, hy⟩, ?_⟩
    change u⁻¹ • (u • x) = x
    rw [smul_smul, inv_mul_cancel₀ hu0.ne', one_smul]
  have ht' : 1 / 2 < t := by linarith
  have hsub : Function.support (F t) ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (hout t ht' x hxK)
  have hcompact : HasCompactSupport (F t) := by
    have hc : IsCompact (tsupport (F t)) :=
      hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
    first
    | exact hc
    | exact hasCompactSupport_iff.mpr hc
    | exact HasCompactSupport.of_support_subset_isCompact hK hsub
  have hF (u : ℝ) : Continuous (F u) := by
    have hsmul : Continuous (fun x : E => u • x) :=
      continuous_const.smul continuous_id
    exact hf.continuous.comp hsmul
  have hD : Continuous (fun p : ℝ × E => D p.1 p.2) :=
    ((hf.continuous_fderiv (by simp)).comp hmul).clm_apply continuous_snd
  have hDt : Continuous (D t) := by
    have hp : Continuous (fun x : E => (t, x)) :=
      continuous_const.prodMk continuous_id
    exact hD.comp hp
  have hint : Integrable (F t) μ :=
    (hF t).integrable_of_hasCompactSupport hcompact
  have hdiff (u : ℝ) (x : E) :
      HasDerivAt (fun v : ℝ => F v x) (D u x) u := by
    have hsmul : HasDerivAt (fun v : ℝ => v • x) x u := by
      have hh := (hasDerivAt_id' u).smul_const x
      simp only [one_smul] at hh
      exact hh
    exact (hf.differentiable (by simp) (u • x)).hasFDerivAt.comp_hasDerivAt u hsmul
  have hprod : IsCompact (Icc (1 / 2 : ℝ) (t + 1) ×ˢ K) :=
    isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ := hprod.exists_bound_of_continuousOn hD.continuousOn
  let bound : E → ℝ := K.indicator (fun _ => C)
  have hb : Integrable bound μ := by
    have hc : IntegrableOn (fun _ : E => C) K μ := by
      first
      | exact integrableOn_const (hK.measure_lt_top (μ := μ))
      | exact integrableOn_const (hK.measure_lt_top (μ := μ)).ne
    exact (integrable_indicator_iff hK.measurableSet).mpr hc
  have hbound : ∀ᵐ x ∂μ, ∀ u ∈ Ioo (1 / 2 : ℝ) (t + 1),
      ‖D u x‖ ≤ bound x := by
    filter_upwards with x
    intro u hu
    by_cases hx : x ∈ K
    · have heq : bound x = C := Set.indicator_of_mem hx _
      rw [heq]
      exact hC (u, x) ⟨⟨hu.1.le, hu.2.le⟩, hx⟩
    · have hevent : (fun v : ℝ => F v x) =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hu.1] with v hv
        exact hout v hv x hx
      have hz : D u x = 0 :=
        (hdiff u x).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hevent)
      simp [bound, hx, hz]
  have hnhds : Ioo (1 / 2 : ℝ) (t + 1) ∈ 𝓝 t :=
    Ioo_mem_nhds ht' (by linarith)
  refine ⟨hcompact, hint, ?_⟩
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (bound := bound) hnhds
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
    hint hDt.aestronglyMeasurable hbound hb
    (Eventually.of_forall fun x u _ => hdiff u x)

private theorem radial_product_hasDerivAt_zero {G : ℝ → ℝ} {t d : ℝ} {n : ℕ}
    (ht : 0 < t) (hd : HasDerivAt G d t)
    (he : (n : ℝ) * G t + t * d = 0) :
    HasDerivAt (fun u : ℝ => u ^ n * G u) 0 t := by
  have hp : HasDerivAt (fun u : ℝ => u ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
    have hh := (hasDerivAt_id' t).pow n
    simp only [mul_one] at hh
    exact hh
  have hzero : (n : ℝ) * t ^ (n - 1) * G t + t ^ n * d = 0 := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add] at he
      have hd0 : d = 0 := (mul_eq_zero.mp he).resolve_left ht.ne'
      simp [hd0]
    | succ m =>
      change (m.succ : ℝ) * t ^ m * G t + t ^ (m + 1) * d = 0
      rw [pow_succ]
      calc
        _ = t ^ m * ((m.succ : ℝ) * G t + t * d) := by ring
        _ = 0 := by rw [he, mul_zero]
  have hprod := hp.mul hd
  rw [hzero] at hprod
  exact hprod

private theorem radial_const_on_Icc {Φ : ℝ → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hd : ∀ t ∈ Icc 1 s, HasDerivAt Φ 0 t) :
    Φ s = Φ 1 := by
  rcases hs.eq_or_lt with heq | hlt
  · rw [heq]
  obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope Φ hlt
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv] at hder
  exact sub_eq_zero.mp
    ((div_eq_zero_iff.mp hder.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

/-- **Homogeneity from the first variation.**  Let `μ` be a locally finite measure with
`∫ (n f + ⟨x, ∇ f⟩) dμ = 0` for all `C¹` functions `f` with compact support in the annulus
`a < |x| < b`.  Then `s ^ n ∫ f (s x) dμ = ∫ f dμ` for `s ≥ 1`, as long as the support of the rescaled
functions `f (t x)`, `1 ≤ t ≤ s`, stays in the annulus. -/
theorem integral_comp_smul_of_radial (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {n : ℕ} {a b : ℝ}
    (ha : 0 < a)
    (h : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b} →
      ∫ x, (n * f x + fderiv ℝ f x x) ∂μ = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {s : ℝ} (hs : 1 ≤ s)
    (hsupp : ∀ t ∈ Icc 1 s, tsupport (fun x => f (t • x)) ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b}) :
    s ^ n * ∫ x, f (s • x) ∂μ = ∫ x, f x ∂μ := by
  let Φ : ℝ → ℝ := fun t => t ^ n * ∫ x, f (t • x) ∂μ
  have hd : ∀ t ∈ Icc 1 s, HasDerivAt Φ 0 t := by
    intro t ht
    obtain ⟨hc, hint, hint', hder⟩ :=
      radial_integral_hasDerivAt μ hf hfc ht.1
    let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
    let g : E → ℝ := fun x => f (t • x)
    have hg : ContDiff ℝ 1 g := hf.comp L.contDiff
    have hDx (x : E) : fderiv ℝ g x x = t * fderiv ℝ f (t • x) x := by
      have hL : HasFDerivAt g ((fderiv ℝ f (L x)).comp L) x :=
        (hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
      rw [hL.fderiv, ContinuousLinearMap.comp_apply]
      change fderiv ℝ f (t • x) (t • x) = t * fderiv ℝ f (t • x) x
      rw [map_smul, smul_eq_mul]
    have hrad := h g hg hc (hsupp t ht)
    simp_rw [hDx] at hrad
    have hintg : Integrable g μ := hint
    rw [integral_add (hintg.const_mul (n : ℝ)) (hint'.const_mul t),
      integral_const_mul, integral_const_mul] at hrad
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact radial_product_hasDerivAt_zero (n := n) ht0 hder hrad
  have heq := radial_const_on_Icc hs hd
  simpa only [Φ, one_pow, one_mul, one_smul] using heq

/-- **Two vertices.**  If `μ` scales with degree `n` about `0` and about `e`, then it is invariant
under the translation by `t e` for every real `t`. -/
theorem map_add_smul_eq_of_two_vertices (μ : Measure E) {n : ℕ} {e : E}
    (h0 : ∀ (r : ℝ) (A : Set E), 0 < r → MeasurableSet A →
      μ ((fun x => r • x) '' A) = ENNReal.ofReal (r ^ n) * μ A)
    (he : ∀ (r : ℝ) (A : Set E), 0 < r → MeasurableSet A →
      μ ((fun x => e + r • (x - e)) '' A) = ENNReal.ofReal (r ^ n) * μ A) (t : ℝ) {A : Set E}
    (hA : MeasurableSet A) : μ ((fun x => x + t • e) '' A) = μ A := by
  have hsmall : ∀ (u : ℝ), u < 1 → ∀ B : Set E, MeasurableSet B →
      μ ((fun x => x + u • e) '' B) = μ B := by
    intro u hu B hB
    let r : ℝ := 1 - u
    have hr : 0 < r := sub_pos.mpr hu
    let C : Set E := (fun x : E => r • x) ⁻¹' B
    have hcont : Continuous (fun x : E => r • x) :=
      continuous_const.smul continuous_id
    have hC : MeasurableSet C := hcont.measurable hB
    have him : (fun x : E => r • x) '' C = B := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        have hcancel : r • (r⁻¹ • x) = x := by
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        refine ⟨r⁻¹ • x, ?_, hcancel⟩
        change r • (r⁻¹ • x) ∈ B
        rwa [hcancel]
    have hfun : (fun x : E => r • x + u • e) =
        (fun x : E => e + r • (x - e)) := by
      funext x
      have hre : r • e = e - u • e := by
        dsimp only [r]
        rw [sub_smul, one_smul]
      rw [smul_sub, hre]
      abel
    have heq : (fun x => x + u • e) '' B =
        (fun x => e + r • (x - e)) '' C := by
      rw [← him, Set.image_image]
      exact congrArg (fun g : E → E => g '' C) hfun
    rw [heq, he r C hr hC, ← h0 r C hr hC, him]
  by_cases ht : t < 1
  · exact hsmall t ht A hA
  · let B : Set E := (fun x => x + t • e) '' A
    have hpre : B = (fun x : E => x - t • e) ⁻¹' A := by
      ext x
      change (∃ y ∈ A, y + t • e = x) ↔ x - t • e ∈ A
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨x - t • e, hx, sub_add_cancel _ _⟩
    have hB : MeasurableSet B := by
      rw [hpre]
      have hc : Continuous (fun x : E => x - t • e) :=
        continuous_id.sub continuous_const
      exact hc.measurable hA
    have hback : (fun x : E => x + (-t) • e) '' B = A := by
      dsimp only [B]
      rw [Set.image_image]
      have hfun : (fun x : E => x + t • e + (-t) • e) = id := by
        funext x
        change x + t • e + (-t) • e = x
        rw [neg_smul]
        abel
      rw [hfun, Set.image_id]
    have hneg : -t < 1 := by linarith
    exact (hsmall (-t) hneg B hB).symm.trans (congrArg μ hback)

end FreeBoundaryYau
