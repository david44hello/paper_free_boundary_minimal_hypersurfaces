-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Two sheets with opposite curvature signs do not touch

The second order argument in Step 5 of the proof of Theorem 3.3, at interior points and at boundary
points of a half space.
-/

@[expose] public section

open Filter Topology Asymptotics Matrix

namespace FreeBoundaryYau

private def sheetQuad {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, x i * B i j * x j

private lemma sheetQuad_sub {n : ℕ} (B₂ B₁ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sheetQuad (B₂ - B₁) x = sheetQuad B₂ x - sheetQuad B₁ x := by
  simp only [sheetQuad, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma sheetQuad_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sheetQuad B (t • x) = t ^ 2 * sheetQuad B x := by
  unfold sheetQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change t * x i * B i j * (t * x j) = t ^ 2 * (x i * B i j * x j)
  ring

private lemma sheetQuad_nonneg_along {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[H] y₀,
      0 ≤ sheetQuad B (y - y₀) / 2 + ε * ‖y - y₀‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ t : ℝ, 0 < t → y₀ + t • x ∈ H) :
    0 ≤ sheetQuad B x := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  have hlim : Tendsto (fun t : ℝ => y₀ + t • x)
      (𝓝[>] (0 : ℝ)) (𝓝[H] y₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono (fun t ht => hx t ht)⟩
    have hc : Continuous (fun t : ℝ => y₀ + t • x) := by fun_prop
    have ht : Tendsto (fun t : ℝ => y₀ + t • x)
        (𝓝[>] (0 : ℝ)) (𝓝 (y₀ + (0 : ℝ) • x)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using ht
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ sheetQuad B x / 2 + ε * ‖x‖ ^ 2 := by
    filter_upwards [hpos] with ε hε
    obtain ⟨t, ht, hu⟩ := (hpos.and (hlim.eventually (h ε hε))).exists
    change 0 ≤ sheetQuad B (y₀ + t • x - y₀) / 2 +
      ε * ‖y₀ + t • x - y₀‖ ^ 2 at hu
    rw [add_sub_cancel_left, sheetQuad_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht] at hu
    refine le_of_mul_le_mul_left ?_ (pow_pos ht 2)
    rw [mul_zero]
    calc
      0 ≤ t ^ 2 * sheetQuad B x / 2 + ε * (t * ‖x‖) ^ 2 := hu
      _ = t ^ 2 * (sheetQuad B x / 2 + ε * ‖x‖ ^ 2) := by ring
  have hc : Continuous (fun ε : ℝ => sheetQuad B x / 2 + ε * ‖x‖ ^ 2) := by
    fun_prop
  have ht : Tendsto (fun ε : ℝ => sheetQuad B x / 2 + ε * ‖x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetQuad B x / 2 + (0 : ℝ) * ‖x‖ ^ 2)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq := ge_of_tendsto ht hbound
  linarith only [hq]

private lemma sheetQuad_nonneg {n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    (hH : H = Set.univ ∨ ∃ i, y₀ i = 0 ∧ H = {y | 0 ≤ y i})
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[H] y₀,
      0 ≤ sheetQuad B (y - y₀) / 2 + ε * ‖y - y₀‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sheetQuad B x := by
  rcases hH with rfl | ⟨i, hi, rfl⟩
  · exact sheetQuad_nonneg_along h x (fun _ _ => Set.mem_univ _)
  · rcases le_total 0 (x i) with hxi | hxi
    · refine sheetQuad_nonneg_along h x ?_
      intro t ht
      change 0 ≤ y₀ i + t * x i
      rw [hi, zero_add]
      exact mul_nonneg ht.le hxi
    · have hn : 0 ≤ sheetQuad B ((-1 : ℝ) • x) := by
        refine sheetQuad_nonneg_along h ((-1 : ℝ) • x) ?_
        intro t ht
        change 0 ≤ y₀ i + t * ((-1 : ℝ) * x i)
        rw [hi, zero_add, neg_one_mul]
        exact mul_nonneg ht.le (neg_nonneg.mpr hxi)
      rwa [sheetQuad_smul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at hn

private lemma sheet_trace_nonneg {n : ℕ}
    {a B : Matrix (Fin n) (Fin n) ℝ}
    (ha : a.PosSemidef)
    (hB : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ sheetQuad B x) :
    0 ≤ (a * B).trace := by
  have hHerm : a.IsHermitian := ha.1
  let U : Matrix (Fin n) (Fin n) ℝ := ↑hHerm.eigenvectorUnitary
  let d : Fin n → ℝ := hHerm.eigenvalues
  have hd : ∀ i, 0 ≤ d i := fun i => ha.eigenvalues_nonneg i
  have hspec : a = U * diagonal d * Uᴴ := by
    exact hHerm.spectral_theorem
  rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc]
  unfold Matrix.trace
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (diagonal d * (Uᴴ * B * U)) i i
  rw [Matrix.diagonal_mul]
  refine mul_nonneg (hd i) ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact hB (WithLp.toLp 2 (fun j => U j i))

/-- **No contact of sheets with mean curvatures `c` and `- c`.**  Near `y₀`, in a set `H` that is the whole space
or a coordinate half space with `y₀` on its boundary, let `u₁ ≤ u₂` have second order expansions at `y₀` with the
same value and the same first order part `ℓ`.  If the symmetric matrices `B₁` and `B₂` of second derivatives
satisfy `tr (a B₁) + β = c` and `tr (a B₂) + β = - c` with a positive semidefinite matrix `a`, then `c ≤ 0`. -/
theorem not_contact_of_opposite_signs {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hH : H = Set.univ ∨ ∃ i, y₀ i = 0 ∧ H = {y | 0 ≤ y i})
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {B₁ B₂ a : Matrix (Fin n) (Fin n) ℝ} {v β c : ℝ} (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (h₁ : (fun y => u₁ y - v - ℓ (y - y₀) - (∑ i, ∑ j, (y - y₀) i * B₁ i j * (y - y₀) j) / 2)
      =o[𝓝[H] y₀] fun y => ‖y - y₀‖ ^ 2)
    (h₂ : (fun y => u₂ y - v - ℓ (y - y₀) - (∑ i, ∑ j, (y - y₀) i * B₂ i j * (y - y₀) j) / 2)
      =o[𝓝[H] y₀] fun y => ‖y - y₀‖ ^ 2)
    (hle : ∀ᶠ y in 𝓝[H] y₀, u₁ y ≤ u₂ y) (ha : a.PosSemidef) (he₁ : (a * B₁).trace + β = c)
    (he₂ : (a * B₂).trace + β = -c) : c ≤ 0 := by
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[H] y₀,
      0 ≤ sheetQuad (B₂ - B₁) (y - y₀) / 2 + ε * ‖y - y₀‖ ^ 2 := by
    intro ε hε
    filter_upwards [hle, (h₂.sub h₁).bound hε] with y hy hr
    change ‖(u₂ y - v - ℓ (y - y₀) - sheetQuad B₂ (y - y₀) / 2) -
      (u₁ y - v - ℓ (y - y₀) - sheetQuad B₁ (y - y₀) / 2)‖ ≤
      ε * ‖‖y - y₀‖ ^ 2‖ at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖y - y₀‖)] at hr
    rw [sheetQuad_sub]
    linarith only [hy, (abs_le.mp hr).2]
  have hq : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ sheetQuad (B₂ - B₁) x :=
    sheetQuad_nonneg hH hbound
  have htr := sheet_trace_nonneg ha hq
  rw [mul_sub, Matrix.trace_sub] at htr
  linarith only [he₁, he₂, htr]

end FreeBoundaryYau
