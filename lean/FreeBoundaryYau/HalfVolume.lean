-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

/-!
# The half-volume isoperimetric constant of a long cylinder

The slicing argument at the end of the proof of Proposition 5.2.  A set `E` of half the volume in the
cylinder `D × [0, T]` has slices of area `a s`, and `p s` is the perimeter of the slice at height `s`.
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

private lemma slice_upper_bound {A η c x y : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hc : 0 < c) (hx : x ≤ A) (hy : 0 ≤ y) (hxy : η ≤ x → c ≤ y) :
    c * x ≤ c * η + A * y := by
  rcases le_total x η with h | h
  · exact (mul_le_mul_of_nonneg_left h hc.le).trans
      (le_add_of_nonneg_right (mul_nonneg hA.le hy))
  · calc
      c * x ≤ c * A := mul_le_mul_of_nonneg_left hx hc.le
      _ = A * c := mul_comm _ _
      _ ≤ A * y := mul_le_mul_of_nonneg_left (hxy h) hA.le
      _ ≤ c * η + A * y := le_add_of_nonneg_left (mul_nonneg hc.le hη.le)

/-- **Lower bound for the perimeter.**  Let `A` be the area of the base, `T` the length of the cylinder and
`a s ∈ [0, A]` the area of the slice at height `s` of a set with half of the volume, `∫ a = A T / 2`.  Suppose
that a slice with area between `η` and `A - η`, `0 < η < A / 2`, has perimeter at least `c > 0`, and that the
total perimeter `P` bounds the integral of the slice perimeters and the differences of the slice areas.  If
`T > A² / (c (A / 2 - η))`, then `P ≥ A - 2 η`. -/
theorem perimeter_ge_of_half_volume {A η c T P : ℝ} (hη : 0 < η) (hηA : η < A / 2) (hc : 0 < c)
    (hT : A ^ 2 / (c * (A / 2 - η)) < T) {a p : ℝ → ℝ} (ha : Measurable a)
    (hp : IntegrableOn p (Icc 0 T)) (ha0 : ∀ s ∈ Icc 0 T, 0 ≤ a s) (haA : ∀ s ∈ Icc 0 T, a s ≤ A)
    (hp0 : ∀ s ∈ Icc 0 T, 0 ≤ p s) (hhalf : ∫ s in Icc 0 T, a s = A * T / 2)
    (hP : ∫ s in Icc 0 T, p s ≤ P)
    (hiso : ∀ s ∈ Icc 0 T, η ≤ a s → a s ≤ A - η → c ≤ p s)
    (hosc : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ᵐ s' ∂(volume.restrict (Icc 0 T)),
      |a s - a s'| ≤ P) : A - 2 * η ≤ P := by
  have hA : 0 < A := by linarith
  have hd : 0 < c * (A / 2 - η) := mul_pos hc (sub_pos.mpr hηA)
  have hT0 : 0 < T := lt_trans (div_pos (pow_pos hA 2) hd) hT
  have hlong : A ^ 2 < T * (c * (A / 2 - η)) := (div_lt_iff₀ hd).mp hT
  refine le_of_not_gt fun hsmall => ?_
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hμ : μ Set.univ = ENNReal.ofReal T := by
    simp [μ, Real.volume_Icc]
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [hμ]
    exact ENNReal.ofReal_lt_top
  have hmem : ∀ᵐ s ∂μ, s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  change Integrable p μ at hp
  change (∫ s, a s ∂μ) = A * T / 2 at hhalf
  change (∫ s, p s ∂μ) ≤ P at hP
  change ∀ᵐ s ∂μ, ∀ᵐ s' ∂μ, |a s - a s'| ≤ P at hosc
  have hai : Integrable a μ := by
    refine (integrable_const A).mono' ha.aestronglyMeasurable ?_
    filter_upwards [hmem] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 s hs)]
    exact haA s hs
  have hconst (b : ℝ) : (∫ _ : ℝ, b ∂μ) = T * b := by
    rw [integral_const, smul_eq_mul, Measure.real, hμ, ENNReal.toReal_ofReal hT0.le]
  have hbudget : A * (∫ s, p s ∂μ) < A ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hP (by linarith)) hA
  have impossible (f : ℝ → ℝ) (hf : Integrable f μ)
      (havg : (∫ s, f s ∂μ) = A * T / 2)
      (hb : ∀ᵐ s ∂μ, c * f s ≤ c * η + A * p s) : False := by
    have hle : (∫ s, c * f s ∂μ) ≤ ∫ s, c * η + A * p s ∂μ :=
      integral_mono_ae (hf.const_mul c)
        ((integrable_const (c * η)).add (hp.const_mul A)) hb
    rw [integral_add (integrable_const (c * η)) (hp.const_mul A), hconst,
      integral_const_mul, integral_const_mul, havg] at hle
    linarith only [hle, hbudget, hlong]
  have hnohigh : ∀ᵐ s ∂μ, a s ≤ A - η := by
    filter_upwards [hosc] with s hs
    refine le_of_not_gt fun hhi => ?_
    refine impossible (fun t => A - a t) ((integrable_const A).sub hai) ?_ ?_
    · rw [integral_sub (integrable_const A) hai, hconst, hhalf]
      linarith
    · filter_upwards [hmem, hs] with t ht hst
      refine slice_upper_bound hA hη hc (by linarith [ha0 t ht]) (hp0 t ht) ?_
      intro hmid
      exact hiso t ht (by linarith only [hhi, hsmall, (abs_le.mp hst).2])
        (by linarith only [hmid])
  apply impossible a hai hhalf
  filter_upwards [hmem, hnohigh] with s hs hu
  exact slice_upper_bound hA hη hc (haA s hs) (hp0 s hs)
    (fun h => hiso s hs h hu)

end FreeBoundaryYau
