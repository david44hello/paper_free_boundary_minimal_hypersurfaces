-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The area of the slices of the polynomial sweepout

The upper estimate in the proof of Proposition 5.2: the pieces of the wall get disjoint intervals of
heights, so that a polynomial of degree at most `p` has at most `p` slices in all of them together.
-/

@[expose] public section

open Set Polynomial

namespace FreeBoundaryYau

/-- **The area of all slices.**  If the piece `i` has area `a i ≤ A` and its heights are shifted into
the interval `J i`, and the `J i` are pairwise disjoint, then the slices at the roots of a nonzero
polynomial of degree at most `p` have total area at most `p A`. -/
theorem sum_slices_le {ι : Type*} (s : Finset ι) {J : ι → Set ℝ}
    (hJ : (s : Set ι).PairwiseDisjoint J) {a : ι → ℝ} {A : ℝ} (ha : ∀ i ∈ s, a i ≤ A) (hA : 0 ≤ A)
    {P : ℝ[X]} (hP : P ≠ 0) {p : ℕ} (hdeg : P.natDegree ≤ p) :
    ∑ i ∈ s, ({x | P.IsRoot x ∧ x ∈ J i}.ncard : ℝ) * a i ≤ p * A := by
  classical
  let t : ι → Finset ℝ := fun i => P.roots.toFinset.filter fun x => x ∈ J i
  have ht (i : ι) : (t i : Set ℝ) = {x | P.IsRoot x ∧ x ∈ J i} := by
    ext x
    simp only [t, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hP, Set.mem_setOf_eq]
  have hd : (s : Set ι).PairwiseDisjoint t := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (hJ hi hj hij)
      (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
  have hsub : s.biUnion t ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  have hc : ∑ i ∈ s, (t i).card ≤ p := by
    calc
      _ = (s.biUnion t).card := (Finset.card_biUnion hd).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := by apply Multiset.toFinset_card_le
      _ ≤ P.natDegree := by apply Polynomial.card_roots'
      _ ≤ p := hdeg
  calc
    _ ≤ ∑ i ∈ s, ((t i).card : ℝ) * A := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← ht i, Set.ncard_coe_finset]
      exact mul_le_mul_of_nonneg_left (ha i hi) (Nat.cast_nonneg _)
    _ = ((∑ i ∈ s, (t i).card : ℕ) : ℝ) * A := by
      rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ p * A := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hA

end FreeBoundaryYau
