-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The test field that excludes minimal cones in an open half space

The divergence identity in Step 5 of the proof of Theorem 3.3.
-/

@[expose] public section

open Module

namespace FreeBoundaryYau

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cone_line_norm_sq (x v : E) :
    HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) (2 * inner ℝ x v) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id _
  have hpoly :=
    ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
      (ht.mul_const (2 * inner ℝ x v))).add
        ((ht.mul ht).mul_const (‖v‖ ^ 2))
  have heq : (fun t : ℝ => ‖x + t • v‖ ^ 2) =
      (fun t : ℝ => ‖x‖ ^ 2 + t * (2 * inner ℝ x v) + t * t * ‖v‖ ^ 2) := by
    funext t
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_smul_right]
    rw [real_inner_comm v x]
    ring
  rw [heq]
  simp only [one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero] at hpoly
  exact hpoly

private lemma cone_line_norm {x : E} (hx : x ≠ 0) (v : E)
    (hl : HasDerivAt (fun t : ℝ => x + t • v) v 0) :
    HasDerivAt (fun t : ℝ => ‖x + t • v‖) (inner ℝ x v / ‖x‖) 0 := by
  have hx0 : x + (0 : ℝ) • v ≠ 0 := by
    simpa only [zero_smul, add_zero] using hx
  have hn := (hl.differentiableAt.norm ℝ hx0).hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ => ‖x + t • v‖ * ‖x + t • v‖)
      (2 * inner ℝ x v) 0 := by
    simpa only [pow_two] using cone_line_norm_sq x v
  have hu := (hn.mul hn).unique hsq
  simp only [zero_smul, add_zero] at hu
  have heq : deriv (fun t : ℝ => ‖x + t • v‖) 0 = inner ℝ x v / ‖x‖ := by
    apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).2
    linarith only [hu]
  rw [← heq]
  exact hn

private lemma cone_field_differentiable {η : ℝ → ℝ} (e : E) {x : E}
    (hx : x ≠ 0) (hη : DifferentiableAt ℝ η ‖x‖) :
    DifferentiableAt ℝ
      (fun y : E => η ‖y‖ • (e - (inner ℝ y e / ‖y‖ ^ 2) • y)) x := by
  have hi : DifferentiableAt ℝ (fun y : E => y) x := differentiableAt_id
  have he : DifferentiableAt ℝ (fun _ : E => e) x := differentiableAt_const _
  have hn : DifferentiableAt ℝ (fun y : E => ‖y‖) x := hi.norm ℝ hx
  have hn2 : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2) x := by
    simp only [pow_two]
    exact hn.mul hn
  have hnum : DifferentiableAt ℝ (fun y : E => inner ℝ y e) x := by
    have h : (fun y : E => inner ℝ y e) = (fun y : E => inner ℝ e y) := by
      funext y
      rw [real_inner_comm]
    rw [h]
    exact (innerSL ℝ e).differentiableAt
  have hrec : DifferentiableAt ℝ (fun t : ℝ => 1 / t) (‖x‖ ^ 2) := by
    have ht : HasDerivAt (fun t : ℝ => t) 1 (‖x‖ ^ 2) := hasDerivAt_id _
    have h := (hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).div ht
      (by exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    exact h.differentiableAt
  have hq : DifferentiableAt ℝ (fun y : E => inner ℝ y e / ‖y‖ ^ 2) x := by
    have hr : DifferentiableAt ℝ (fun y : E => 1 / ‖y‖ ^ 2) x :=
      hrec.comp x hn2
    simp only [one_div] at hr
    simp only [div_eq_mul_inv]
    exact hnum.mul hr
  exact (hη.comp x hn).smul (he.sub (hq.smul hi))

set_option maxHeartbeats 600000 in
private lemma cone_field_diagonal {η : ℝ → ℝ} (e : E) {x : E}
    (hx : x ≠ 0) (hη : DifferentiableAt ℝ η ‖x‖) (v : E) (hv : ‖v‖ = 1) :
    inner ℝ (fderiv ℝ
      (fun y : E => η ‖y‖ • (e - (inner ℝ y e / ‖y‖ ^ 2) • y)) x v) v =
      (deriv η ‖x‖ / ‖x‖ - η ‖x‖ / ‖x‖ ^ 2) *
        (inner ℝ x v * inner ℝ e v) +
      (2 * η ‖x‖ * inner ℝ x e / (‖x‖ ^ 2) ^ 2 -
        deriv η ‖x‖ / ‖x‖ * (inner ℝ x e / ‖x‖ ^ 2)) *
        (inner ℝ x v * inner ℝ x v) -
      η ‖x‖ * (inner ℝ x e / ‖x‖ ^ 2) := by
  let X : E → E := fun y => η ‖y‖ • (e - (inner ℝ y e / ‖y‖ ^ 2) • y)
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id _
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add
      (ht.smul (hasDerivAt_const (0 : ℝ) v))
    simp only [zero_smul, one_smul, zero_add, add_zero] at h
    exact h
  have hnum : HasDerivAt (fun t : ℝ => inner ℝ (x + t • v) e)
      (inner ℝ v e) 0 := by
    simp only [inner_add_left, real_inner_smul_left]
    have h := (hasDerivAt_const (0 : ℝ) (inner ℝ x e)).add
      (ht.mul_const (inner ℝ v e))
    simp only [zero_add, one_mul] at h
    exact h
  have hq := hnum.div (cone_line_norm_sq x v)
    (by simpa only [zero_smul, add_zero] using pow_ne_zero 2 hr)
  have hη0 : HasDerivAt η (deriv η ‖x‖) ‖x + (0 : ℝ) • v‖ := by
    simpa only [zero_smul, add_zero] using hη.hasDerivAt
  have hc := hη0.comp (0 : ℝ) (cone_line_norm hx v hl)
  let z := x + (0 : ℝ) • v
  have hz : z = x := by simp only [z, zero_smul, add_zero]
  have hline : HasDerivAt (X ∘ (fun t : ℝ => x + t • v))
      (η ‖z‖ • ((0 : E) - ((inner ℝ z e / ‖z‖ ^ 2) • v +
          ((inner ℝ v e * ‖z‖ ^ 2 - inner ℝ z e * (2 * inner ℝ x v)) /
            (‖z‖ ^ 2) ^ 2) • z)) +
        (deriv η ‖x‖ * (inner ℝ x v / ‖x‖)) •
          (e - (inner ℝ z e / ‖z‖ ^ 2) • z)) 0 := by
    have h := hc.smul ((hasDerivAt_const (0 : ℝ) e).sub (hq.smul hl))
    exact h
  rw [hz] at hline
  have hX : DifferentiableAt ℝ X x := cone_field_differentiable e hx hη
  have hX0 : HasFDerivAt X (fderiv ℝ X x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hX.hasFDerivAt
  have hcomp : HasDerivAt (X ∘ (fun t : ℝ => x + t • v))
      (fderiv ℝ X x v) 0 :=
    hX0.comp_hasDerivAt (0 : ℝ) hl
  have hd := hcomp.unique hline
  change inner ℝ (fderiv ℝ X x v) v = _
  rw [hd]
  simp only [inner_add_left, inner_sub_left, inner_zero_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  rw [real_inner_comm v e]
  field_simp
  <;> ring

private lemma cone_inner_sum [FiniteDimensional ℝ E]
    (P : Submodule ℝ E) {x : E} (hxP : x ∈ P) (a : E) :
    ∑ i, inner ℝ x (stdOrthonormalBasis ℝ P i : E) *
      inner ℝ a (stdOrthonormalBasis ℝ P i : E) = inner ℝ x a := by
  let b := stdOrthonormalBasis ℝ P
  let z : P := ⟨x, hxP⟩
  have hexp : ∑ i, inner ℝ (b i : E) x • (b i : E) = x := by
    have h := congrArg P.subtype (b.sum_repr z)
    rw [map_sum] at h
    simp only [map_smul, OrthonormalBasis.repr_apply_apply] at h
    exact h
  calc
    _ = ∑ i, inner ℝ (inner ℝ (b i : E) x • (b i : E)) a := by
      refine Finset.sum_congr rfl ?_
      intro i _
      change inner ℝ x (b i : E) * inner ℝ a (b i : E) =
        inner ℝ (inner ℝ (b i : E) x • (b i : E)) a
      rw [real_inner_smul_left, real_inner_comm x (b i : E),
        real_inner_comm a (b i : E)]
    _ = inner ℝ x a := by
      rw [← sum_inner, hexp]

end

/-- **The divergence of the spherical gradient field.**  Let `η` be differentiable at `|x|`, and let
`X(x) = η(|x|) (e - ⟨x, e⟩ / |x|² x)`.  Along a subspace `P` that contains `x ≠ 0` its divergence is
`- (dim P - 1) η(|x|) ⟨x, e⟩ / |x|²`.  So it has a sign where `⟨x, e⟩` has one, if `η > 0` and `dim P ≥ 2`. -/
theorem sum_inner_fderiv_cone_field {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {η : ℝ → ℝ} (e : E) {x : E} (hx : x ≠ 0)
    (hη : DifferentiableAt ℝ η ‖x‖) (P : Submodule ℝ E) (hxP : x ∈ P) :
    ∑ i, inner ℝ (fderiv ℝ (fun y : E => η ‖y‖ • (e - (inner ℝ y e / ‖y‖ ^ 2) • y)) x
        (stdOrthonormalBasis ℝ P i : E)) (stdOrthonormalBasis ℝ P i : E) =
      -((finrank ℝ P : ℝ) - 1) * η ‖x‖ * (inner ℝ x e / ‖x‖ ^ 2) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiag (i : Fin (finrank ℝ P)) :=
    cone_field_diagonal e hx hη (stdOrthonormalBasis ℝ P i : E)
      ((stdOrthonormalBasis ℝ P).orthonormal.1 i)
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    cone_inner_sum P hxP e, cone_inner_sum P hxP x,
    real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  <;> ring

end FreeBoundaryYau
