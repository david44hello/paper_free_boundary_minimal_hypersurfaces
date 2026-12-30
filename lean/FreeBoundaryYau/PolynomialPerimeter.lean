-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.PolynomialFamily
public import FreeBoundaryYau.PolynomialSlices
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The perimeter of the polynomial family in the vertical direction

Upper estimate of Proposition 5.2: tested with vertical fields, the horizontal slices of the polynomial
family on the product end have total area at most `p A`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Polynomial

namespace FreeBoundaryYau

private theorem sign_const {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ s ∈ Ioo a b, f s ≠ 0) :
    (∀ s ∈ Ioo a b, f s < 0) ∨ ∀ s ∈ Ioo a b, 0 < f s := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hne
  obtain ⟨z, hz, hz0⟩ := (isPreconnected_Ioo (a := a) (b := b)).intermediate_value hy hx hf.continuousOn
    ⟨hy0, hx0⟩
  exact h z hz hz0

private theorem integral_piece {f φ : ℝ → ℝ} (hf : Continuous f) (hφ : ContDiff ℝ 1 φ) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ s ∈ Ioo a b, f s ≠ 0) :
    ∫ s in {s | s ∈ Ioo a b ∧ f s < 0}, deriv φ s = φ b - φ a ∨
      ∫ s in {s | s ∈ Ioo a b ∧ f s < 0}, deriv φ s = 0 := by
  rcases sign_const hf h with hs | hs
  · left
    have : {s | s ∈ Ioo a b ∧ f s < 0} = Ioo a b := by
      ext s
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hs s hx⟩⟩
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_deriv_eq_sub (fun x _ => (hφ.differentiable (by simp)) x) ?_
    exact (hφ.continuous_deriv le_rfl).intervalIntegrable _ _
  · right
    have : {s | s ∈ Ioo a b ∧ f s < 0} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun hx => (hs s hx).le
    rw [this, setIntegral_empty]

private theorem integral_below {f φ : ℝ → ℝ} (hf : Continuous f) (hφ : ContDiff ℝ 1 φ) (hφ0 : φ 0 = 0)
    (hbd : ∀ s, |φ s| ≤ 1) (R : Finset ℝ) :
    ∀ t : ℝ, 0 < t → (∀ r ∈ R, r ∈ Ioo 0 t) → (∀ s ∈ Ioo 0 t, s ∉ R → f s ≠ 0) →
      ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
        |(∫ s in {s | s ∈ Ioo 0 t ∧ f s < 0}, deriv φ s) - c * φ t| ≤ R.card := by
  classical
  induction R using Finset.induction_on_max with
  | empty =>
    intro t ht _ hne
    rcases integral_piece hf hφ ht.le (fun s hs => hne s hs (by simp)) with h | h
    · exact ⟨1, Or.inr rfl, by rw [h, hφ0]; simp⟩
    · exact ⟨0, Or.inl rfl, by rw [h]; simp⟩
  | insert r R hmax ih =>
    intro t ht hR hne
    have hr : r ∈ Ioo 0 t := hR r (Finset.mem_insert_self _ _)
    have hrR : r ∉ R := fun h => lt_irrefl _ (hmax r h)
    obtain ⟨c, hc, hI⟩ := ih r hr.1 (fun x hx => ⟨(hR x (Finset.mem_insert_of_mem hx)).1, hmax x hx⟩)
      (fun s hs hsR => hne s ⟨hs.1, hs.2.trans hr.2⟩ (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hs.2.ne, hsR⟩))
    have hdint : ∀ u v : ℝ, IntegrableOn (deriv φ) (Ioo u v) := fun u v =>
      ((hφ.continuous_deriv le_rfl).integrableOn_Icc (a := u) (b := v)).mono_set Ioo_subset_Icc_self
    have hneg : MeasurableSet {s | f s < 0} := (isOpen_lt hf continuous_const).measurableSet
    have hsplit : ∫ s in {s | s ∈ Ioo 0 t ∧ f s < 0}, deriv φ s =
        (∫ s in {s | s ∈ Ioo 0 r ∧ f s < 0}, deriv φ s) +
          ∫ s in {s | s ∈ Ioo r t ∧ f s < 0}, deriv φ s := by
      rw [← setIntegral_union]
      · refine setIntegral_congr_set ?_
        have hnull : ∀ᵐ s : ℝ, s ≠ r := by simp [ae_iff]
        filter_upwards [hnull] with s hs
        change (s ∈ Ioo 0 t ∧ f s < 0) ↔ ((s ∈ Ioo 0 r ∧ f s < 0) ∨ (s ∈ Ioo r t ∧ f s < 0))
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hs with h | h
          · exact Or.inl ⟨⟨h1.1, h⟩, h2⟩
          · exact Or.inr ⟨⟨h, h1.2⟩, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1.1, h1.2.trans hr.2⟩, h2⟩
          · exact ⟨⟨hr.1.trans h1.1, h1.2⟩, h2⟩
      · rw [Set.disjoint_left]
        rintro s ⟨h1, _⟩ ⟨h2, _⟩
        exact lt_asymm h1.2 h2.1
      · exact measurableSet_Ioo.inter hneg
      · exact (hdint 0 r).mono_set fun s hs => hs.1
      · exact (hdint r t).mono_set fun s hs => hs.1
    have hcard : ((insert r R).card : ℝ) = R.card + 1 := by
      rw [Finset.card_insert_of_notMem hrR]
      push_cast
      ring
    have hb := abs_le.1 (hbd r)
    have hI' := abs_le.1 hI
    rcases integral_piece hf hφ hr.2.le (fun s hs => hne s ⟨hr.1.trans hs.1, hs.2⟩ (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hs.1.ne', fun h => lt_asymm hs.1 (hmax s h)⟩)) with h | h
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [hsplit, h, hcard, abs_le]
      rcases hc with rfl | rfl <;> constructor <;> linarith [hI'.1, hI'.2, hb.1, hb.2]
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [hsplit, h, hcard, abs_le]
      rcases hc with rfl | rfl <;> constructor <;> linarith [hI'.1, hI'.2, hb.1, hb.2]

/-- **The one-dimensional perimeter of a polynomial set.**  Let `Q` be a nonzero polynomial.  For every `C¹`
function `φ` with support in `(0, T)` and `|φ| ≤ 1` the integral of `φ'` over the part of `(0, T)` where `Q` is
negative is at most the number of the zeros of `Q` in `(0, T)`. -/
theorem integral_deriv_le_ncard {Q : ℝ[X]} (hQ : Q ≠ 0) {T : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : Function.support φ ⊆ Ioo 0 T) (hbd : ∀ s, |φ s| ≤ 1) :
    ∫ s in {s | s ∈ Ioo 0 T ∧ Q.eval s < 0}, deriv φ s ≤ ({s | Q.IsRoot s ∧ s ∈ Ioo 0 T}.ncard : ℝ) := by
  classical
  rcases le_or_gt T 0 with hT | hT
  · have : {s : ℝ | s ∈ Ioo 0 T ∧ Q.eval s < 0} = ∅ := by
      ext s
      simp [Ioo_eq_empty (not_lt.2 hT)]
    rw [this, setIntegral_empty]
    positivity
  have hfin : {s | Q.IsRoot s ∧ s ∈ Ioo 0 T}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hQ).subset fun s hs => hs.1
  have h0 : φ 0 = 0 := by
    by_contra h
    exact lt_irrefl _ (hsupp h).1
  have h1 : φ T = 0 := by
    by_contra h
    exact lt_irrefl _ (hsupp h).2
  obtain ⟨c, _, hc⟩ := integral_below (f := fun s => Q.eval s) Q.continuous hφ h0 hbd hfin.toFinset T hT
    (fun r hr => ((hfin.mem_toFinset).1 hr).2) (fun s hs hsR h => hsR ((hfin.mem_toFinset).2 ⟨h, hs⟩))
  rw [h1, mul_zero, sub_zero, ← ncard_eq_toFinset_card _ hfin] at hc
  exact (le_abs_self _).trans hc

/-- The polynomial with the coefficients `v`. -/
private noncomputable def coeffPoly {p : ℕ} (v : Fin (p + 1) → ℝ) : ℝ[X] := ∑ j, C (v j) * X ^ (j : ℕ)

private theorem eval_coeffPoly {p : ℕ} (v : Fin (p + 1) → ℝ) (x : ℝ) :
    (coeffPoly v).eval x = ∑ j, v j * x ^ (j : ℕ) := by
  simp [coeffPoly, Polynomial.eval_finsetSum]

private theorem coeffPoly_ne_zero {p : ℕ} {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) : coeffPoly v ≠ 0 := by
  classical
  intro h
  apply hv
  funext i
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff (i : ℕ)) h
  simp only [coeffPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    have : (i : ℕ) ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
    simp [this]
  · simp

private theorem natDegree_coeffPoly {p : ℕ} (v : Fin (p + 1) → ℝ) : (coeffPoly v).natDegree ≤ p := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem slice_le {Y : Type*} {p : ℕ} {τ : Y → ℝ} {T : ℝ} {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) (y : Y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : Function.support φ ⊆ Ioo 0 T) (hbd : ∀ s, |φ s| ≤ 1) :
    ∫ s in {s | (y, s) ∈ polyPhase τ T v}, deriv φ s ≤
      ({x | (coeffPoly v).IsRoot x ∧ x ∈ Ioo (τ y) (τ y + T)}.ncard : ℝ) := by
  set Q : ℝ[X] := (coeffPoly v).comp (X + C (τ y)) with hQdef
  have heval : ∀ s, Q.eval s = ∑ j, v j * (s + τ y) ^ (j : ℕ) := by
    intro s
    rw [hQdef, Polynomial.eval_comp, eval_coeffPoly]
    simp
  have hQ : Q ≠ 0 := by
    intro h
    apply coeffPoly_ne_zero hv
    have h2 := congrArg (fun R : ℝ[X] => R.comp (X - C (τ y))) h
    simpa [hQdef, Polynomial.comp_assoc] using h2
  have hset : ∫ s in {s | (y, s) ∈ polyPhase τ T v}, deriv φ s =
      ∫ s in {s | s ∈ Ioo 0 T ∧ Q.eval s < 0}, deriv φ s := by
    refine setIntegral_congr_set ?_
    have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    have hT : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff]
    filter_upwards [h0, hT] with s hs hs'
    change (s ∈ Icc 0 T ∧ ∑ j, v j * (s + τ y) ^ (j : ℕ) < 0) ↔ (s ∈ Ioo 0 T ∧ Q.eval s < 0)
    rw [heval]
    exact ⟨fun h => ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm hs), lt_of_le_of_ne h.1.2 hs'⟩, h.2⟩,
      fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩⟩
  rw [hset]
  refine (integral_deriv_le_ncard hQ hφ hsupp hbd).trans (le_of_eq ?_)
  have himg : {x | (coeffPoly v).IsRoot x ∧ x ∈ Ioo (τ y) (τ y + T)} =
      (fun s => s + τ y) '' {s | Q.IsRoot s ∧ s ∈ Ioo 0 T} := by
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨x - τ y, ⟨?_, by linarith, by linarith⟩, by ring⟩
      rw [Polynomial.IsRoot, heval]
      rw [Polynomial.IsRoot, eval_coeffPoly] at h1
      simpa using h1
    · rintro ⟨s, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, by linarith, by linarith⟩
      rw [Polynomial.IsRoot, heval] at h1
      rw [Polynomial.IsRoot, eval_coeffPoly]
      exact h1
  rw [himg, ncard_image_of_injective _ (add_left_injective (τ y))]

/-- **The horizontal slices of the polynomial family** (Proposition 5.2, upper estimate).  Let the base `Y`
with its finite area measure `μ` be the disjoint union of finitely many pieces `B i` of area at most `A`, and let
the height shift be the constant `t i` on `B i`, with pairwise disjoint intervals `(t i, t i + T)`.  Let `φ` be a
vertical test function: `φ y` is `C¹` with support in `(0, T)`, and `|φ| ≤ 1`.  Then the integral of `∂_s φ` over
the set `{P_v (s + τ) < 0}`, `v ≠ 0`, is at most `p A`. -/
theorem integral_polyPhase_le {Y ι : Type*} [MeasurableSpace Y] {p : ℕ} (μ : Measure Y) [IsFiniteMeasure μ]
    (I : Finset ι) {B : ι → Set Y} (hB : ∀ i ∈ I, MeasurableSet (B i))
    (hBd : (I : Set ι).PairwiseDisjoint B) (hBu : ⋃ i ∈ I, B i = univ) {τ : Y → ℝ} (hτ : Measurable τ)
    {t : ι → ℝ} (hτt : ∀ i ∈ I, ∀ y ∈ B i, τ y = t i) {T A : ℝ}
    (hJ : (I : Set ι).PairwiseDisjoint fun i => Ioo (t i) (t i + T)) (hA0 : 0 ≤ A)
    (hA : ∀ i ∈ I, (μ (B i)).toReal ≤ A) {φ : Y → ℝ → ℝ} (hφ : ∀ y, ContDiff ℝ 1 (φ y))
    (hsupp : ∀ y, Function.support (φ y) ⊆ Ioo 0 T) (hbd : ∀ y s, |φ y s| ≤ 1)
    (hint : Integrable (fun q : Y × ℝ => deriv (φ q.1) q.2) (μ.prod (volume : Measure ℝ)))
    {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    ∫ q in polyPhase τ T v, deriv (φ q.1) q.2 ∂(μ.prod (volume : Measure ℝ)) ≤ p * A := by
  classical
  have hm := measurableSet_polyPhase hτ T v
  have hind : Integrable ((polyPhase τ T v).indicator fun q : Y × ℝ => deriv (φ q.1) q.2)
      (μ.prod (volume : Measure ℝ)) := hint.indicator hm
  have hinner : ∀ y, ∫ s, (polyPhase τ T v).indicator (fun q : Y × ℝ => deriv (φ q.1) q.2) (y, s) =
      ∫ s in {s | (y, s) ∈ polyPhase τ T v}, deriv (φ y) s := by
    intro y
    exact integral_indicator (f := deriv (φ y)) (μ := (volume : Measure ℝ))
      (measurable_prodMk_left (x := y) hm)
  rw [← integral_indicator hm, integral_prod _ hind]
  set N : ι → ℝ := fun i => ({x | (coeffPoly v).IsRoot x ∧ x ∈ Ioo (t i) (t i + T)}.ncard : ℝ) with hN
  have hsum : ∫ y, (∫ s, (polyPhase τ T v).indicator (fun q : Y × ℝ => deriv (φ q.1) q.2) (y, s)) ∂μ =
      ∑ i ∈ I, ∫ y in B i, (∫ s, (polyPhase τ T v).indicator (fun q : Y × ℝ => deriv (φ q.1) q.2) (y, s)) ∂μ := by
    rw [← integral_biUnion_finset I hB hBd fun i _ => hind.integral_prod_left.integrableOn, hBu,
      setIntegral_univ]
  rw [hsum]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_)
    (sum_slices_le I hJ hA hA0 (coeffPoly_ne_zero hv) (natDegree_coeffPoly v))
  calc ∫ y in B i, (∫ s, (polyPhase τ T v).indicator (fun q : Y × ℝ => deriv (φ q.1) q.2) (y, s)) ∂μ
      ≤ ∫ _ in B i, N i ∂μ := by
        refine setIntegral_mono_on hind.integral_prod_left.integrableOn (integrable_const _).integrableOn
          (hB i hi) fun y hy => ?_
        rw [hinner y]
        have h := slice_le (τ := τ) (T := T) hv y (hφ y) (hsupp y) (hbd y)
        rwa [hτt i hi y hy] at h
    _ = N i * (μ (B i)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        rfl

end FreeBoundaryYau
