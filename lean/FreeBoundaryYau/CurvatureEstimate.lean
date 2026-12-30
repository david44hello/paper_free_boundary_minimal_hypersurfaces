-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic

/-!
# Algebra of the curvature estimate for constant mean curvature

The inequalities in Step 2 of the proof of Theorem 3.3.  A self-adjoint map `T` stands for the second
fundamental form at a point, `|A|²` is the sum of the `‖T (b i)‖²` over an orthonormal basis, and the
trace of `T` is the mean curvature.
-/

@[expose] public section

namespace FreeBoundaryYau

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private lemma finite_of_onb (b : OrthonormalBasis (Fin n) ℝ E) :
    FiniteDimensional ℝ E := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] E := b.toBasis.equivFun.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

private lemma sum_coord_sq (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    (∑ i, inner ℝ (b i) x ^ 2) = ‖x‖ ^ 2 := by
  calc
    _ = inner ℝ (∑ i, b.repr x i • b i) x := by
      simp only [sum_inner, real_inner_smul_left, b.repr_apply_apply, pow_two]
    _ = _ := by rw [b.sum_repr, real_inner_self_eq_norm_sq]

private lemma one_le_dim_of_unit (b : OrthonormalBasis (Fin n) ℝ E)
    {v : E} (hv : ‖v‖ = 1) : 1 ≤ n := by
  cases n with
  | zero =>
    have h := sum_coord_sq b v
    simp [hv] at h
  | succ m =>
    exact Nat.succ_le_succ (Nat.zero_le m)

private lemma trace_in_basis (b : OrthonormalBasis (Fin n) ℝ E) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ∑ i, inner ℝ (b i) (T (b i)) := by
  letI : FiniteDimensional ℝ E := finite_of_onb b
  apply LinearMap.trace_eq_sum_inner

private lemma norm_sum_eq_trace (b : OrthonormalBasis (Fin n) ℝ E)
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    (∑ i, ‖T (b i)‖ ^ 2) = LinearMap.trace ℝ E (T.comp T) := by
  rw [trace_in_basis b]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [LinearMap.comp_apply, ← hT (b i) (T (b i)), real_inner_self_eq_norm_sq]

private lemma sq_le_of_sum_eq_zero (hn : 1 ≤ n) (f : Fin n → ℝ)
    (hf : ∑ j, f j = 0) (i : Fin n) :
    f i ^ 2 ≤ ((n : ℝ) - 1) / n * ∑ j, f j ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  let s := Finset.univ.erase i
  have hsum : (∑ j ∈ s, f j) = -f i := by
    have h : (∑ j ∈ s, f j) + f i = 0 :=
      (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).trans hf
    linarith only [h]
  have hsq : (∑ j ∈ s, f j ^ 2) = (∑ j, f j ^ 2) - f i ^ 2 := by
    exact eq_sub_of_add_eq
      (Finset.sum_erase_add Finset.univ (fun j => f j ^ 2) (Finset.mem_univ i))
  have hcard : (s.card : ℝ) = (n : ℝ) - 1 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    hsum, neg_sq, hsq, hcard] at hcs
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  nlinarith only [hcs]

private lemma young_sq {γ : ℝ} (hγ : 0 < γ) (x y : ℝ) :
    (x + y) ^ 2 ≤ (1 + γ) * x ^ 2 + (1 + γ⁻¹) * y ^ 2 := by
  have hid : (x + y) ^ 2 + (γ * x - y) ^ 2 / γ =
      (1 + γ) * x ^ 2 + (1 + γ⁻¹) * y ^ 2 := by
    field_simp
    <;> ring
  rw [← hid]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hγ.le)

private lemma norm_shift_lower (x y : E) (c : ℝ) :
    ‖x‖ ^ 2 + 2 * c * inner ℝ y x ≤ ‖x + c • y‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm y x]
  nlinarith only [sq_nonneg ‖c • y‖]

/-- **The trace-free Kato inequality**: `|Å(v)|² ≤ (n - 1) / n |Å|²` for a unit vector `v` and a symmetric linear
map `Å` with trace zero.  Here `|Å|² = ∑ |Å(b_i)|²` is the Hilbert-Schmidt norm. -/
theorem norm_sq_le_of_trace_eq_zero (b : OrthonormalBasis (Fin n) ℝ E) {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) (htr : LinearMap.trace ℝ E T = 0) {v : E} (hv : ‖v‖ = 1) :
    ‖T v‖ ^ 2 ≤ ((n : ℝ) - 1) / n * ∑ i, ‖T (b i)‖ ^ 2 := by
  letI : FiniteDimensional ℝ E := finite_of_onb b
  have hn := one_le_dim_of_unit b hv
  have hdim : Module.finrank ℝ E = n := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis b.toBasis
  let e := hT.eigenvectorBasis hdim
  have he : ∀ i : Fin n, ∃ a : ℝ, T (e i) = a • e i := by
    intro i
    exact ⟨_, hT.apply_eigenvectorBasis hdim i⟩
  choose f hf using he
  have hftr : ∑ i, f i = 0 := by
    rw [trace_in_basis e] at htr
    simpa only [hf, inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.1, one_pow, mul_one] using htr
  have hsum : (∑ i, ‖T (b i)‖ ^ 2) = ∑ i, f i ^ 2 := by
    rw [norm_sum_eq_trace b hT, ← norm_sum_eq_trace e hT]
    simp only [hf, norm_smul, e.orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs]
  have hvsum : (∑ i, inner ℝ (e i) v ^ 2) = 1 := by
    rw [sum_coord_sq e v, hv, one_pow]
  rw [hsum, ← sum_coord_sq e (T v)]
  calc
    _ ≤ ∑ i, (((n : ℝ) - 1) / n * ∑ j, f j ^ 2) *
        inner ℝ (e i) v ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [← hT (e i) v, hf i, real_inner_smul_left, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_of_sum_eq_zero hn f hftr i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hvsum, mul_one]

/-- **The Kato-Young inequality for constant mean curvature** `H`, the trace of the symmetric linear map `T`, for a
unit vector `v` and every `γ > 0`, with the Hilbert-Schmidt norm of `T`. -/
theorem norm_sq_le_of_trace (b : OrthonormalBasis (Fin n) ℝ E) {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : 0 < γ) :
    ‖T v‖ ^ 2 ≤ (1 + γ) * (((n : ℝ) - 1) / n) * ∑ i, ‖T (b i)‖ ^ 2 +
      (1 + γ⁻¹) / n ^ 2 * LinearMap.trace ℝ E T ^ 2 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast one_le_dim_of_unit b hv
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  have hcoef : 0 ≤ ((n : ℝ) - 1) / n :=
    div_nonneg (sub_nonneg.mpr hn) hn0.le
  let c : ℝ := LinearMap.trace ℝ E T / n
  let S : E →ₗ[ℝ] E := T - c • LinearMap.id
  have hS_apply (x : E) : S x = T x - c • x := by
    rfl
  have hdecomp (x : E) : T x = S x + c • x := by
    rw [hS_apply, sub_add_cancel]
  have hS : S.IsSymmetric := by
    intro x y
    rw [hS_apply, hS_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, inner_smul_right, hT x y]
  have hc : (n : ℝ) * c = LinearMap.trace ℝ E T := by
    dsimp [c]
    field_simp
  have hdiag (i : Fin n) :
      inner ℝ (b i) (S (b i)) = inner ℝ (b i) (T (b i)) - c := by
    rw [hS_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one]
  have htrS : LinearMap.trace ℝ E S = 0 := by
    rw [trace_in_basis b S]
    simp only [hdiag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← trace_in_basis b T, hc, sub_self]
  have henergy : (∑ i, ‖S (b i)‖ ^ 2) ≤ ∑ i, ‖T (b i)‖ ^ 2 := by
    calc
      _ = ∑ i, (‖S (b i)‖ ^ 2 + 2 * c * inner ℝ (b i) (S (b i))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← trace_in_basis b S,
          htrS, mul_zero, add_zero]
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [hdecomp (b i)]
        exact norm_shift_lower (S (b i)) (b i) c
  have hkato : ‖S v‖ ^ 2 ≤ ((n : ℝ) - 1) / n * ∑ i, ‖T (b i)‖ ^ 2 :=
    (norm_sq_le_of_trace_eq_zero b hS htrS hv).trans
      (mul_le_mul_of_nonneg_left henergy hcoef)
  calc
    ‖T v‖ ^ 2 = ‖S v + c • v‖ ^ 2 := by rw [hdecomp v]
    _ ≤ (‖S v‖ + ‖c • v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ (1 + γ) * ‖S v‖ ^ 2 + (1 + γ⁻¹) * ‖c • v‖ ^ 2 :=
      young_sq hγ _ _
    _ ≤ (1 + γ) * ((((n : ℝ) - 1) / n) * ∑ i, ‖T (b i)‖ ^ 2) +
        (1 + γ⁻¹) * ‖c • v‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hkato (by positivity)) le_rfl
    _ = _ := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
      dsimp [c]
      rw [div_pow]
      ring

/-- **The coefficient of `|A|²` in the Caccioppoli inequality.**  Let `n ≥ 1`.  With `α = 1 / (8 n)` and
`γ = 1 / (32 n (1 + α))` the coefficient `(1 + α) / n - k g - α g² - 4 (1 + α) γ` has a positive lower
bound for `0 ≤ g ≤ 1` and `0 ≤ k ≤ 1 / (4 n)`. -/
theorem caccioppoli_coefficient (hn : 1 ≤ n) {α γ k g : ℝ} (hα : α = 1 / (8 * n))
    (hγ : γ = 1 / (32 * n * (1 + α))) (hk : 0 ≤ k) (hk' : k ≤ 1 / (4 * n)) (hg : 0 ≤ g)
    (hg' : g ≤ 1) :
    1 / (2 * (n : ℝ)) + 1 / (8 * n ^ 2) ≤ (1 + α) / n - k * g - α * g ^ 2 - 4 * (1 + α) * γ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  have ha : 0 < α := by
    rw [hα]
    positivity
  have hcost : 4 * (1 + α) * γ = 1 / (8 * n) := by
    rw [hγ]
    have ha' : 0 < 1 + α := by positivity
    field_simp
    <;> ring
  have hmain : 1 / (2 * (n : ℝ)) + 1 / (8 * n ^ 2) =
      (1 + α) / n - 1 / (4 * n) - α - 1 / (8 * n) := by
    rw [hα]
    field_simp
    <;> ring
  have hkg : k * g ≤ 1 / (4 * n) :=
    (mul_le_of_le_one_right hk hg').trans hk'
  have hg2 : g ^ 2 ≤ 1 := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hg hg').trans hg'
  have hag : α * g ^ 2 ≤ α := mul_le_of_le_one_right ha.le hg2
  rw [hmain, hcost]
  exact sub_le_sub (sub_le_sub (sub_le_sub le_rfl hkg) hag) le_rfl

/-- The combination of the stability inequality with the Kato-Young inequality, for `n ≥ 1`, `0 < γ ≤ 1` and
`0 ≤ g ≤ 1`: `(1 - γ) (1 - g²) - (1 + γ (1 - g²)) (1 + γ) (n - 1) / n - γ g² ≥ 1 / n - g² - 4 γ`. -/
theorem stability_kato_combination (hn : 1 ≤ n) {γ g : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hg : 0 ≤ g)
    (hg' : g ≤ 1) :
    1 / (n : ℝ) - g ^ 2 - 4 * γ ≤ (1 - γ) * (1 - g ^ 2)
      - (1 + γ * (1 - g ^ 2)) * (1 + γ) * (((n : ℝ) - 1) / n) - γ * g ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  let r : ℝ := ((n : ℝ) - 1) / n
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hn') hn0.le
  have hr' : r ≤ 1 := by
    dsimp [r]
    rw [div_le_iff₀ hn0]
    linarith
  have hprod : (1 + γ * (1 - g ^ 2)) * (1 + γ) ≤ 1 + 3 * γ := by
    calc
      _ ≤ (1 + γ) * (1 + γ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact add_le_add le_rfl
          (mul_le_of_le_one_right hγ.le (sub_le_self _ (sq_nonneg g)))
      _ ≤ _ := by
        nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr hγ')]
  have hbound : (1 + γ * (1 - g ^ 2)) * (1 + γ) * r ≤ r + 3 * γ := by
    calc
      _ ≤ (1 + 3 * γ) * r := mul_le_mul_of_nonneg_right hprod hr
      _ ≤ _ := by
        rw [add_mul, one_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hr')
  have hid : 1 / (n : ℝ) + r = 1 := by
    dsimp [r]
    rw [← add_div]
    field_simp
    <;> ring
  dsimp [r] at hbound hid
  nlinarith only [hbound, hid]

end FreeBoundaryYau
