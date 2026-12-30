-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The trace estimate for a sum of kernels

A finite sum of the functions `(σ / (p + σ)) ^ b`, where `p` is a squared distance to a point, has
negative traces of its Hessian over all hyperplanes, and its gradient is controlled by these traces.
Adding such a sum to a function keeps the estimate of the strict maximum principle.
-/

@[expose] public section

namespace FreeBoundaryYau

section

variable {ι : Type*} [Fintype ι] {ν : ι → ℝ}

theorem hypTrace_add (a a' : ι → ι → ℝ) :
    hypTrace ν (fun i j => a i j + a' i j) = hypTrace ν a + hypTrace ν a' := by
  simp only [hypTrace, mul_add, Finset.sum_add_distrib]
  ring

theorem hypTrace_const_mul (r : ℝ) (a : ι → ι → ℝ) :
    hypTrace ν (fun i j => r * a i j) = r * hypTrace ν a := by
  simp only [hypTrace, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hypTrace_sum {κ : Type*} (t : Finset κ) (a : κ → ι → ι → ℝ) :
    hypTrace ν (fun i j => ∑ k ∈ t, a k i j) = ∑ k ∈ t, hypTrace ν (a k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hypTrace]
  | insert k t hk ih => simp only [Finset.sum_insert hk, hypTrace_add, ih]

theorem hypTrace_mul_self (d : ι → ℝ) : hypTrace ν (fun i j => d i * d j) = hypSq ν d := by
  simp only [hypTrace, hypSq]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem hypSq_nonneg (hν : ∑ i, ν i ^ 2 = 1) (z : ι → ℝ) : 0 ≤ hypSq ν z := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z ν
  rw [hν, mul_one] at h
  exact sub_nonneg.2 h

theorem hypSq_le (z : ι → ℝ) : hypSq ν z ≤ ∑ i, z i ^ 2 :=
  sub_le_self _ (sq_nonneg _)

theorem hypSq_le_two_mul (hν : ∑ i, ν i ^ 2 = 1) (z g : ι → ℝ) :
    hypSq ν z ≤ 2 * hypSq ν (fun i => z i + g i) + 2 * hypSq ν g := by
  have h := hypSq_nonneg hν (fun i => z i + 2 * g i)
  have h1 : 2 * hypSq ν (fun i => z i + g i) + 2 * hypSq ν g - hypSq ν z =
      hypSq ν (fun i => z i + 2 * g i) := by
    simp only [hypSq, add_mul, add_sq, Finset.sum_add_distrib, mul_assoc, mul_pow,
      ← Finset.mul_sum]
    have h2 : ∑ i, z i * (2 * g i) = 2 * ∑ i, z i * g i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    ring
  linarith

end

/-- The powers of `σ / (s + σ)` and their derivatives. -/
theorem hasDerivAt_kernel {σ s : ℝ} (hσ : σ ≠ 0) (hs : s + σ ≠ 0) (b : ℕ) :
    HasDerivAt (fun r : ℝ => (σ / (r + σ)) ^ b) (-(b / σ) * (σ / (s + σ)) ^ (b + 1)) s := by
  have h1 : HasDerivAt (fun r : ℝ => r + σ) 1 s := (hasDerivAt_id s).add_const σ
  have h2 : HasDerivAt (fun r : ℝ => σ / (r + σ)) (-σ / (s + σ) ^ 2) s := by
    refine ((hasDerivAt_const s σ).fun_div h1 hs).congr_deriv ?_
    ring
  have h3 := h2.fun_pow b
  refine h3.congr_deriv ?_
  rcases b with - | b
  · simp
  · have h4 : (σ / (s + σ)) ^ (b + 1 + 1) = (σ / (s + σ)) ^ b * (σ / (s + σ)) ^ 2 := by ring
    rw [h4, Nat.add_sub_cancel]
    field_simp

/-- One kernel.  Here `u = σ / (p + σ)`, `A` is the Hessian and `d` the gradient of the squared
distance `p`. -/
theorem hypTrace_kernel_le {n b : ℕ} (hb : 2 * b + 5 ≤ n) {ν : Fin (n + 1) → ℝ} {p σ : ℝ}
    (hp : 0 ≤ p) (hσ : 0 < σ) {A : Fin (n + 1) → Fin (n + 1) → ℝ} {d : Fin (n + 1) → ℝ}
    (hA : 2 * (n : ℝ) - 1 ≤ hypTrace ν A) (hd : ∑ i, d i ^ 2 ≤ (4 + 4 / (n : ℝ)) * p) :
    hypTrace ν (fun i j => -(b / σ) * (σ / (p + σ)) ^ (b + 1) * A i j +
        -(b / σ) * (-((b + 1 : ℕ) / σ) * (σ / (p + σ)) ^ (b + 2)) * (d i * d j)) ≤
      -(b * ((σ / (p + σ)) ^ (b + 1) / σ)) := by
  rw [hypTrace_add, hypTrace_const_mul, hypTrace_const_mul, hypTrace_mul_self]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpσ : 0 < p + σ := by linarith
  set u : ℝ := σ / (p + σ) with hu
  have hu0 : 0 < u := div_pos hσ hpσ
  set τ : ℝ := u ^ (b + 1) / σ with hτ
  have hτ0 : 0 < τ := by positivity
  have hup : u * p / σ ≤ 1 := by
    rw [hu, div_le_one hσ, div_mul_eq_mul_div, div_le_iff₀ hpσ]
    nlinarith
  have hup0 : 0 ≤ u * p / σ := by positivity
  have hbR : 2 * (b : ℝ) + 5 ≤ n := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have e1 : -(b / σ) * u ^ (b + 1) * hypTrace ν A = -(b * τ * hypTrace ν A) := by
    rw [hτ]; ring
  have e2 : -(b / σ) * (-((b + 1 : ℕ) / σ) * u ^ (b + 2)) * hypSq ν d =
      b * τ * ((b + 1) * (u * hypSq ν d / σ)) := by
    rw [hτ]; push_cast; ring
  rw [e1, e2]
  have h1 : u * hypSq ν d / σ ≤ 4 + 4 / (n : ℝ) := by
    have h2 : u * hypSq ν d / σ ≤ u * ((4 + 4 / (n : ℝ)) * p) / σ := by
      gcongr
      exact (hypSq_le d).trans hd
    have h3 : u * ((4 + 4 / (n : ℝ)) * p) / σ = (4 + 4 / (n : ℝ)) * (u * p / σ) := by ring
    have h4 : (4 + 4 / (n : ℝ)) * (u * p / σ) ≤ (4 + 4 / (n : ℝ)) * 1 := by gcongr
    linarith
  have h5 : ((b : ℝ) + 1) * (4 + 4 / (n : ℝ)) ≤ 2 * n - 4 := by
    have h6 : ((b : ℝ) + 1) * (4 + 4 / (n : ℝ)) ≤ ((n : ℝ) - 3) / 2 * (4 + 4 / (n : ℝ)) := by
      gcongr
      linarith
    have h7 : ((n : ℝ) - 3) / 2 * (4 + 4 / (n : ℝ)) = 2 * n - 4 - 6 / n := by
      field_simp
      ring
    have h8 : 0 < 6 / (n : ℝ) := by positivity
    linarith
  have h6 : ((b : ℝ) + 1) * (u * hypSq ν d / σ) ≤ 2 * n - 4 :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h5
  have h7 : 0 ≤ b * τ := by positivity
  have h8 : b * τ * (((b : ℝ) + 1) * (u * hypSq ν d / σ)) ≤ b * τ * (2 * n - 4) :=
    mul_le_mul_of_nonneg_left h6 h7
  have h9 : b * τ * (2 * (n : ℝ) - 1) ≤ b * τ * hypTrace ν A := mul_le_mul_of_nonneg_left hA h7
  nlinarith

/-- **Adding kernels keeps the trace estimate.**  If the trace of `a` over the hyperplane orthogonal
to `ν` is at most `-c + C |z^T|²` and a finite sum of kernels is small, then the same estimate holds
with `2 C` after the sum of kernels is added. -/
theorem hypTrace_add_kernels_le {κ : Type*} {t : Finset κ} {n b : ℕ} (hb : 2 * b + 5 ≤ n)
    {ν : Fin (n + 1) → ℝ} (hν : ∑ i, ν i ^ 2 = 1) {p σ : κ → ℝ} (hp : ∀ k ∈ t, 0 ≤ p k)
    (hσ : ∀ k ∈ t, 0 < σ k) {A : κ → Fin (n + 1) → Fin (n + 1) → ℝ} {d : κ → Fin (n + 1) → ℝ}
    (hA : ∀ k ∈ t, 2 * (n : ℝ) - 1 ≤ hypTrace ν (A k))
    (hd : ∀ k ∈ t, ∑ i, d k i ^ 2 ≤ (4 + 4 / (n : ℝ)) * p k) {c C : ℝ} (hC : 0 ≤ C)
    {a : Fin (n + 1) → Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℝ}
    (ha : hypTrace ν a ≤ -c + C * hypSq ν z)
    (hsmall : 16 * C * b * ∑ k ∈ t, (σ k / (p k + σ k)) ^ b ≤ 1) :
    hypTrace ν (fun i j => a i j + ∑ k ∈ t, (-(b / σ k) * (σ k / (p k + σ k)) ^ (b + 1) * A k i j +
        -(b / σ k) * (-((b + 1 : ℕ) / σ k) * (σ k / (p k + σ k)) ^ (b + 2)) * (d k i * d k j))) ≤
      -c + 2 * C * hypSq ν (fun i => z i +
        ∑ k ∈ t, -(b / σ k) * (σ k / (p k + σ k)) ^ (b + 1) * d k i) := by
  set u : κ → ℝ := fun k => σ k / (p k + σ k) with hu
  set τ : κ → ℝ := fun k => u k ^ (b + 1) / σ k with hτ
  set g : Fin (n + 1) → ℝ := fun i => ∑ k ∈ t, -(b / σ k) * (σ k / (p k + σ k)) ^ (b + 1) * d k i
    with hg
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu0 : ∀ k ∈ t, 0 < u k := fun k hk =>
    div_pos (hσ k hk) (by have := hp k hk; have := hσ k hk; linarith)
  have hτ0 : ∀ k ∈ t, 0 ≤ τ k := fun k hk =>
    div_nonneg (pow_nonneg (hu0 k hk).le _) (hσ k hk).le
  -- the traces of the kernels
  have h1 : hypTrace ν (fun i j => ∑ k ∈ t, (-(b / σ k) * (σ k / (p k + σ k)) ^ (b + 1) * A k i j +
        -(b / σ k) * (-((b + 1 : ℕ) / σ k) * (σ k / (p k + σ k)) ^ (b + 2)) * (d k i * d k j))) ≤
      -(b * ∑ k ∈ t, τ k) := by
    rw [hypTrace_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k hk =>
      hypTrace_kernel_le hb (hp k hk) (hσ k hk) (hA k hk) (hd k hk)
  -- the gradient of the sum of the kernels
  have h2 : ∑ i, g i ^ 2 ≤ b ^ 2 * (8 * (∑ k ∈ t, τ k) * ∑ k ∈ t, u k ^ b) := by
    have e1 : ∀ i, g i ^ 2 = b ^ 2 * (∑ k ∈ t, τ k * d k i) ^ 2 := by
      intro i
      have : g i = -(b * ∑ k ∈ t, τ k * d k i) := by
        rw [hg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [hτ, hu]; ring
      rw [this]; ring
    simp only [e1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have e2 : ∀ i, (∑ k ∈ t, τ k * d k i) ^ 2 ≤ (∑ k ∈ t, τ k) * ∑ k ∈ t, τ k * d k i ^ 2 :=
      fun i => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t hτ0
        (fun k hk => mul_nonneg (hτ0 k hk) (sq_nonneg _)) (fun k _ => le_of_eq (by ring))
    refine (Finset.sum_le_sum fun i _ => e2 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_comm (8 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg hτ0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.mul_sum]
    have hpσ : 0 < p k + σ k := by have := hp k hk; have := hσ k hk; linarith
    have e3 : ∑ i, d k i ^ 2 ≤ 8 * p k := by
      refine (hd k hk).trans (mul_le_mul_of_nonneg_right ?_ (hp k hk))
      have : 4 / (n : ℝ) ≤ 4 := div_le_self (by norm_num) hn
      linarith
    have e4 : u k * p k / σ k ≤ 1 := by
      simp only [hu]
      rw [div_le_one (hσ k hk), div_mul_eq_mul_div, div_le_iff₀ hpσ]
      have := hσ k hk
      nlinarith
    calc τ k * ∑ i, d k i ^ 2 ≤ τ k * (8 * p k) := mul_le_mul_of_nonneg_left e3 (hτ0 k hk)
      _ = 8 * u k ^ b * (u k * p k / σ k) := by simp only [hτ]; ring
      _ ≤ 8 * u k ^ b * 1 := by
          refine mul_le_mul_of_nonneg_left e4 ?_
          have := pow_nonneg (hu0 k hk).le b
          positivity
      _ = 8 * u k ^ b := mul_one _
  rw [hypTrace_add]
  have h3 := hypSq_le_two_mul hν z g
  have h4 : hypSq ν g ≤ b ^ 2 * (8 * (∑ k ∈ t, τ k) * ∑ k ∈ t, u k ^ b) := (hypSq_le g).trans h2
  have hT : 0 ≤ ∑ k ∈ t, τ k := Finset.sum_nonneg hτ0
  have h5 : C * hypSq ν z ≤ C * (2 * hypSq ν (fun i => z i + g i) + 2 * hypSq ν g) :=
    mul_le_mul_of_nonneg_left h3 hC
  have h6 : C * hypSq ν g ≤ C * (b ^ 2 * (8 * (∑ k ∈ t, τ k) * ∑ k ∈ t, u k ^ b)) :=
    mul_le_mul_of_nonneg_left h4 hC
  have h7 : (16 * C * b * ∑ k ∈ t, u k ^ b) * (b * ∑ k ∈ t, τ k) ≤ 1 * (b * ∑ k ∈ t, τ k) :=
    mul_le_mul_of_nonneg_right hsmall (by positivity)
  linarith

end FreeBoundaryYau
