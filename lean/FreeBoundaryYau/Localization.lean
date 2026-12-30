-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Topology.Compactness.Compact

/-!
# A one-sided barrier can be dropped

The submodularity argument in the proofs of Theorem 2.1 (Step 2) and Lemma 2.8.  The functional
`P A` stands for the perimeter of `A` in an open set `B`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace FreeBoundaryYau

private theorem local_competitor {X : Type*} {B K G E : Set X}
    (hG : symmDiff G E ⊆ K) (A C : Set X)
    (h : ∀ x ∈ B, (x ∈ G ↔ x ∈ E) → (x ∈ A ↔ x ∈ C)) :
    ∃ F : Set X, symmDiff F C ⊆ K ∧ F ∩ B = A ∩ B := by
  refine ⟨(A ∩ B) ∪ (C \ B), ?_, ?_⟩
  · intro x hx
    by_contra hxK
    have hGE : x ∈ G ↔ x ∈ E := by
      constructor
      · intro hg
        by_contra he
        exact hxK (hG (Or.inl ⟨hg, he⟩))
      · intro he
        by_contra hg
        exact hxK (hG (Or.inr ⟨he, hg⟩))
    have hFC : x ∈ (A ∩ B) ∪ (C \ B) ↔ x ∈ C := by
      by_cases hxB : x ∈ B
      · simpa [hxB] using h x hxB hGE
      · simp [hxB]
    rcases hx with h₁ | h₂
    · exact h₁.2 (hFC.mp h₁.1)
    · exact h₂.2 (hFC.mpr h₂.1)
  · ext x
    by_cases hxB : x ∈ B <;> simp [hxB]

private theorem cancel_finite_barrier {a b c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : a + c ≤ b + c) : a ≤ b := by
  apply (ENNReal.add_le_add_iff_right hc).mp
  simpa only [add_comm] using h

/-- Let `P` be a submodular functional that depends only on `A ∩ B`.  Let `E` be a minimizer among
the sets that lie in `D` inside `B`, and let `D` be a minimizer among the larger sets with `P D` finite,
always for changes with compact support in `B`.  Then `E` is a minimizer among all sets. -/
theorem le_of_minimizing_below_barrier {X : Type*} [TopologicalSpace X] {B : Set X}
    {P : Set X → ℝ≥0∞} (hlocal : ∀ A C, A ∩ B = C ∩ B → P A = P C)
    (hsub : ∀ A C, P (A ∩ C) + P (A ∪ C) ≤ P A + P C) {E D : Set X} (hED : E ∩ B ⊆ D)
    (hD : P D ≠ ⊤)
    (hE : ∀ G, (∃ K ⊆ B, IsCompact K ∧ symmDiff G E ⊆ K) → G ∩ B ⊆ D → P E ≤ P G)
    (hDmin : ∀ H, (∃ K ⊆ B, IsCompact K ∧ symmDiff H D ⊆ K) → D ∩ B ⊆ H → P D ≤ P H)
    {G : Set X} (hG : ∃ K ⊆ B, IsCompact K ∧ symmDiff G E ⊆ K) : P E ≤ P G := by
  obtain ⟨K, hKB, hK, hGK⟩ := hG
  obtain ⟨F, hFK, hFB⟩ :=
    local_competitor (B := B) hGK (G ∩ D) E (by
      intro x hxB hGE
      constructor
      · intro hx
        exact hGE.mp hx.1
      · intro hx
        exact ⟨hGE.mpr hx, hED ⟨hx, hxB⟩⟩)
  obtain ⟨H, hHK, hHB⟩ :=
    local_competitor (B := B) hGK (G ∪ D) D (by
      intro x hxB hGE
      constructor
      · rintro (hg | hd)
        · exact hED ⟨hGE.mp hg, hxB⟩
        · exact hd
      · intro hd
        exact Or.inr hd)
  have h₁ : P E ≤ P (G ∩ D) := by
    rw [← hlocal F (G ∩ D) hFB]
    apply hE F ⟨K, hKB, hK, hFK⟩
    rw [hFB]
    intro x hx
    exact hx.1.2
  have h₂ : P D ≤ P (G ∪ D) := by
    rw [← hlocal H (G ∪ D) hHB]
    apply hDmin H ⟨K, hKB, hK, hHK⟩
    intro x hx
    have hxH : x ∈ H ∩ B := by
      rw [hHB]
      exact ⟨Or.inr hx.1, hx.2⟩
    exact hxH.1
  exact cancel_finite_barrier hD ((add_le_add h₁ h₂).trans (hsub G D))

/-- The same with the barrier on the other side. -/
theorem le_of_minimizing_above_barrier {X : Type*} [TopologicalSpace X] {B : Set X}
    {P : Set X → ℝ≥0∞} (hlocal : ∀ A C, A ∩ B = C ∩ B → P A = P C)
    (hsub : ∀ A C, P (A ∩ C) + P (A ∪ C) ≤ P A + P C) {E D : Set X} (hED : D ∩ B ⊆ E)
    (hD : P D ≠ ⊤)
    (hE : ∀ G, (∃ K ⊆ B, IsCompact K ∧ symmDiff G E ⊆ K) → D ∩ B ⊆ G → P E ≤ P G)
    (hDmin : ∀ H, (∃ K ⊆ B, IsCompact K ∧ symmDiff H D ⊆ K) → H ∩ B ⊆ D → P D ≤ P H)
    {G : Set X} (hG : ∃ K ⊆ B, IsCompact K ∧ symmDiff G E ⊆ K) : P E ≤ P G := by
  obtain ⟨K, hKB, hK, hGK⟩ := hG
  obtain ⟨F, hFK, hFB⟩ :=
    local_competitor (B := B) hGK (G ∪ D) E (by
      intro x hxB hGE
      constructor
      · rintro (hg | hd)
        · exact hGE.mp hg
        · exact hED ⟨hd, hxB⟩
      · intro he
        exact Or.inl (hGE.mpr he))
  obtain ⟨H, hHK, hHB⟩ :=
    local_competitor (B := B) hGK (G ∩ D) D (by
      intro x hxB hGE
      constructor
      · intro hx
        exact hx.2
      · intro hd
        exact ⟨hGE.mpr (hED ⟨hd, hxB⟩), hd⟩)
  have h₁ : P E ≤ P (G ∪ D) := by
    rw [← hlocal F (G ∪ D) hFB]
    apply hE F ⟨K, hKB, hK, hFK⟩
    intro x hx
    have hxF : x ∈ F ∩ B := by
      rw [hFB]
      exact ⟨Or.inr hx.1, hx.2⟩
    exact hxF.1
  have h₂ : P D ≤ P (G ∩ D) := by
    rw [← hlocal H (G ∩ D) hHB]
    apply hDmin H ⟨K, hKB, hK, hHK⟩
    rw [hHB]
    intro x hx
    exact hx.1.2
  apply cancel_finite_barrier hD
  calc
    P E + P D = P D + P E := add_comm _ _
    _ ≤ P (G ∩ D) + P (G ∪ D) := add_le_add h₂ h₁
    _ ≤ P G + P D := hsub G D

end FreeBoundaryYau
