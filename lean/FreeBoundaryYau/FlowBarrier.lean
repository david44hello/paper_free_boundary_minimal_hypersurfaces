-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

/-!
# The exterior is invariant under an outward flow

The Gronwall argument in the proof of the outward inequality (OV) of Lemma 4.3.
-/

@[expose] public section

open Set Manifold Filter
open scoped ContDiff Topology

namespace FreeBoundaryYau

private theorem nonpos_of_strict_right_deriv_at_zero {f d : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 b))
    (hd : ∀ x ∈ Ico 0 b, HasDerivWithinAt f (d x) (Ici x) x)
    (h : ∀ x ∈ Ico 0 b, f x = 0 → d x < 0)
    (h0 : f 0 ≤ 0) : f b ≤ 0 := by
  apply le_of_not_gt
  intro hpos
  let S : Set (Icc (0 : ℝ) b) := {x | f x ≤ 0}
  have hc : Continuous (fun x : Icc (0 : ℝ) b => f x) :=
    continuousOn_iff_continuous_restrict.mp hf
  have hs : IsClosed S := isClosed_le hc continuous_const
  have hne : S.Nonempty := ⟨⟨0, le_rfl, hb⟩, h0⟩
  obtain ⟨x, hx, hmax⟩ := hs.isCompact.exists_isMaxOn hne
    (show ContinuousOn (fun y : Icc (0 : ℝ) b => (y : ℝ)) S from
      continuous_subtype_val.continuousOn)
  have hfx : f x ≤ 0 := hx
  have hxb : (x : ℝ) < b := by
    refine lt_of_le_of_ne x.property.2 ?_
    intro he
    rw [he] at hfx
    exact hpos.not_ge hfx
  have hxI : (x : ℝ) ∈ Ico 0 b := ⟨x.property.1, hxb⟩
  have hright : ∀ᶠ y in 𝓝[>] (x : ℝ), 0 ≤ f y := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb)] with y hy hyb
    have hxy : (x : ℝ) < y := hy
    have hyb' : y < b := hyb
    apply le_of_not_gt
    intro hneg
    let z : Icc (0 : ℝ) b := ⟨y, x.property.1.trans hxy.le, hyb'.le⟩
    have hz : z ∈ S := hneg.le
    exact hxy.not_ge (hmax hz)
  have hcont : ContinuousWithinAt f (Ioi (x : ℝ)) (x : ℝ) :=
    (hd x hxI).continuousWithinAt.mono Ioi_subset_Ici_self
  have heq : f x = 0 :=
    le_antisymm hfx (ge_of_tendsto hcont.tendsto hright)
  have hslope : Tendsto (slope f (x : ℝ)) (𝓝[>] (x : ℝ)) (𝓝 (d x)) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp (hd x hxI)).mono_left
    apply nhdsWithin_mono
    intro y hy
    have hxy : (x : ℝ) < y := hy
    exact ⟨hxy.le, hxy.ne'⟩
  have hdx : 0 ≤ d x := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin, hright] with y hy hfy
    have hxy : (x : ℝ) < y := hy
    rw [slope_def_field, heq, sub_zero]
    exact div_nonneg hfy (sub_nonneg.mpr hxy.le)
  exact (h x hxI heq).not_ge hdx

/-- A function with `g' ≤ C g` wherever `g ≥ 0` stays nonpositive. -/
theorem nonpos_of_deriv_le {g g' : ℝ → ℝ} {C τ : ℝ} (hg : ContinuousOn g (Icc 0 τ))
    (hg' : ∀ t ∈ Ico 0 τ, HasDerivWithinAt g (g' t) (Ici t) t)
    (h : ∀ t ∈ Ico 0 τ, 0 ≤ g t → g' t ≤ C * g t) (h0 : g 0 ≤ 0) : ∀ t ∈ Icc 0 τ, g t ≤ 0 := by
  intro t ht
  apply le_of_not_gt
  intro hpos
  let a := (g t / 2) / Real.exp ((C + 1) * t)
  let B : ℝ → ℝ := fun x => a * Real.exp ((C + 1) * x)
  have ha : 0 < a := div_pos (half_pos hpos) (Real.exp_pos _)
  have hBpos (x : ℝ) : 0 < B x := mul_pos ha (Real.exp_pos _)
  have hB (x : ℝ) : HasDerivAt B ((C + 1) * B x) x := by
    have hlin : HasDerivAt (fun y : ℝ => (C + 1) * y) (C + 1) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (C + 1)
    have he := (Real.hasDerivAt_exp ((C + 1) * x)).comp x hlin
    have hval : (C + 1) * B x = a * (Real.exp ((C + 1) * x) * (C + 1)) := by
      unfold B
      ring
    rw [hval]
    exact he.const_mul a
  have hBc : Continuous B :=
    continuous_iff_continuousAt.mpr fun x => (hB x).continuousAt
  have hgB : g t - B t ≤ 0 := by
    refine nonpos_of_strict_right_deriv_at_zero
      (f := fun x => g x - B x) (d := fun x => g' x - (C + 1) * B x)
      ht.1 ?_ ?_ ?_ ?_
    · exact (hg.mono (Icc_subset_Icc_right ht.2)).sub hBc.continuousOn
    · intro x hx
      exact (hg' x ⟨hx.1, hx.2.trans_le ht.2⟩).sub (hB x).hasDerivWithinAt
    · intro x hx hzero
      have heq : g x = B x := sub_eq_zero.mp hzero
      have hb := h x ⟨hx.1, hx.2.trans_le ht.2⟩ ((hBpos x).le.trans heq.ge)
      rw [heq] at hb
      exact sub_neg.mpr (hb.trans_lt
        (mul_lt_mul_of_pos_right (lt_add_of_pos_right C zero_lt_one) (hBpos x)))
    · exact sub_nonpos.mpr (h0.trans (hBpos 0).le)
  have hBt : B t = g t / 2 :=
    div_mul_cancel₀ _ (Real.exp_pos ((C + 1) * t)).ne'
  rw [hBt] at hgB
  exact (half_lt_self hpos).not_ge (sub_nonpos.mp hgB)

/-- **The exterior is invariant.**  Let `u` be a function that is differentiable on the open set `V`, for
example the signed distance to the boundary on a collar, and let `X` be a vector field with `X u ≤ C u` at the
points of `V` where `u ≥ 0`, as for a field that points outward.  An integral curve of `X` for the times
`0 ≤ t ≤ τ` in `V` that starts in `{u ≤ 0}` stays there. -/
theorem nonpos_of_isMIntegralCurve {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {V : Set M} (hV : IsOpen V) {u : M → ℝ} (hu : MDifferentiableOn I 𝓘(ℝ) u V)
    {X : ∀ p : M, TangentSpace I p} {C : ℝ}
    (hX : ∀ p ∈ V, 0 ≤ u p → mvfderiv I u p (X p) ≤ C * u p) {γ : ℝ → M} {τ : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Icc 0 τ)) (hγV : ∀ t ∈ Icc 0 τ, γ t ∈ V) (h0 : u (γ 0) ≤ 0) :
    ∀ t ∈ Icc 0 τ, u (γ t) ≤ 0 := by
  have hderiv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun t => u (γ t)) (mvfderiv I u (γ t) (X (γ t))) (Icc 0 τ) t := by
    intro t ht
    letI : ContinuousSMul ℝ ℝ :=
      ⟨show Continuous (fun p : ℝ × ℝ => p.1 * p.2) from
        continuous_fst.mul continuous_snd⟩
    let L : ℝ →L[ℝ] ℝ :=
      (mvfderiv I u (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))
    have h1 : MDifferentiableAt I 𝓘(ℝ) u (γ t) :=
      (hu _ (hγV t ht)).mdifferentiableAt (hV.mem_nhds (hγV t ht))
    have hF : HasFDerivWithinAt (u ∘ γ) L (Icc 0 τ) t := by
      apply hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
      exact h1.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
    have hL : L 1 = mvfderiv I u (γ t) (X (γ t)) := by
      change mvfderiv I u (γ t) ((1 : ℝ) • X (γ t)) = _
      rw [one_smul]
    rw [← hL]
    exact hF.hasDerivWithinAt
  refine nonpos_of_deriv_le (g' := fun t => mvfderiv I u (γ t) (X (γ t))) (C := C)
    (fun t ht => (hderiv t ht).continuousWithinAt) (fun t ht => ?_)
    (fun t ht hpos => hX _ (hγV t (Ico_subset_Icc_self ht)) hpos) h0
  exact (hderiv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE_of_mem ht) fun x hx => hx)

end FreeBoundaryYau
