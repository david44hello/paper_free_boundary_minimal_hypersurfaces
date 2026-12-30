-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Tactic.NormNum

/-!
# Small fillings of the difference of two phases

A set and its complement have the same relative boundary.  Two boundaries that are close have a unique
small filling, and around a small cell the fillings cancel (Section 4.2).
-/

@[expose] public section

open Set MeasureTheory
open scoped symmDiff ENNReal

namespace FreeBoundaryYau

variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ]

private theorem mem_delta_iff {A B : Set P} {x : P} :
    x ∈ A ∆ B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) :=
  Iff.rfl

private theorem delta_compl (A B : Set P) :
    A ∆ Bᶜ = (A ∆ B)ᶜ := by
  ext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [mem_delta_iff, ha, hb]

private theorem measurable_delta {A B : Set P}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet (A ∆ B) :=
  (ha.diff hb).union (hb.diff ha)

private theorem sum_lt_of_twice_lt {a b t : ℝ≥0∞}
    (ha : 2 * a < t) (hb : 2 * b < t) :
    a + b < t := by
  rw [two_mul] at ha hb
  rcases le_total a b with h | h
  · exact lt_of_le_of_lt (add_le_add h le_rfl) hb
  · exact lt_of_le_of_lt (add_le_add le_rfl h) ha

private theorem twice_sum_lt_of_four_lt {a b t : ℝ≥0∞}
    (ha : 4 * a < t) (hb : 4 * b < t) :
    2 * (a + b) < t := by
  have hfour : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [hfour, mul_assoc] at ha hb
  rw [mul_add]
  exact sum_lt_of_twice_lt ha hb

/-- **The small filling.**  Let `E` and `F` be measurable sets in a space of finite measure.  One of the two
fillings has at most half of the total volume, and two fillings with less than half of the volume agree up to
a null set. -/
theorem exists_small_filling {E F : Set P} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∃ Q, MeasurableSet Q ∧ IsFilling μ E F Q ∧ 2 * μ Q ≤ μ univ) ∧
      ∀ Q Q', IsFilling μ E F Q → IsFilling μ E F Q' → 2 * μ Q < μ univ → 2 * μ Q' < μ univ →
        Q =ᵐ[μ] Q' := by
  have hA : MeasurableSet (E ∆ F) := measurable_delta hE hF
  have hB : MeasurableSet (E ∆ Fᶜ) := measurable_delta hE hF.compl
  have hsum : μ (E ∆ F) + μ (E ∆ Fᶜ) = μ univ := by
    rw [delta_compl]
    exact measure_add_measure_compl hA
  constructor
  · rcases le_total (μ (E ∆ F)) (μ (E ∆ Fᶜ)) with h | h
    · refine ⟨E ∆ F, hA, Or.inl ?_, ?_⟩
      · filter_upwards with x
        exact Iff.rfl
      · rw [two_mul, ← hsum]
        exact add_le_add le_rfl h
    · refine ⟨E ∆ Fᶜ, hB, Or.inr ?_, ?_⟩
      · filter_upwards with x
        exact Iff.rfl
      · rw [two_mul, ← hsum]
        exact add_le_add h le_rfl
  · intro Q Q' hq hq' hs hs'
    have hlt : μ Q + μ Q' < μ univ := sum_lt_of_twice_lt hs hs'
    rcases hq with hq | hq <;> rcases hq' with hq' | hq'
    · exact hq.trans hq'.symm
    · rw [measure_congr hq, measure_congr hq', hsum] at hlt
      exact (lt_irrefl _ hlt).elim
    · rw [measure_congr hq, measure_congr hq', add_comm, hsum] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact hq.trans hq'.symm

private theorem ae_delta {X Y A B C : Set P}
    (hx : X =ᵐ[μ] A) (hy : Y =ᵐ[μ] B) (he : A ∆ B = C) :
    X ∆ Y =ᵐ[μ] C := by
  subst C
  filter_upwards [hx, hy] with x hxa hyb
  rw [mem_delta_iff, mem_delta_iff]
  exact or_congr (and_congr hxa (not_congr hyb))
    (and_congr hyb (not_congr hxa))

private theorem compose_fillings {A B C X Y : Set P}
    (hx : IsFilling μ A B X) (hy : IsFilling μ B C Y) :
    IsFilling μ A C (X ∆ Y) := by
  have hsame (D : Set P) : (A ∆ B) ∆ (B ∆ D) = A ∆ D := by
    ext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      by_cases hd : x ∈ D <;> simp [mem_delta_iff, ha, hb, hd]
  have hflip (D : Set P) : (A ∆ Bᶜ) ∆ (B ∆ D) = A ∆ Dᶜ := by
    ext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      by_cases hd : x ∈ D <;> simp [mem_delta_iff, ha, hb, hd]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (ae_delta μ hx hy (hsame C))
  · exact Or.inr (ae_delta μ hx hy (hsame Cᶜ))
  · exact Or.inr (ae_delta μ hx hy (hflip C))
  · exact Or.inl (ae_delta μ hx hy (by rw [hflip, compl_compl]))

private theorem measure_delta_le (A B : Set P) :
    μ (A ∆ B) ≤ μ A + μ B := by
  refine le_trans (measure_mono ?_) (measure_union_le A B)
  intro x hx
  rcases mem_delta_iff.mp hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem group_four_deltas (A B C D : Set P) :
    A ∆ B ∆ C ∆ D = (A ∆ B) ∆ (C ∆ D) := by
  ext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;>
      simp [mem_delta_iff, ha, hb, hc, hd]

private theorem self_filling_null {A Q : Set P}
    (hq : IsFilling μ A A Q) (hs : μ Q < μ univ) :
    μ Q = 0 := by
  have he : A ∆ A = (∅ : Set P) := by
    ext x
    simp [mem_delta_iff]
  rcases hq with hq | hq
  · rw [measure_congr hq, he, measure_empty]
  · rw [measure_congr hq, delta_compl, he, compl_empty] at hs
    exact (lt_irrefl _ hs).elim

/-- **The fillings around a cell cancel.**  In a space of finite measure let `Q₁, …, Q₄` be fillings along the
four edges of a two-dimensional cell with measurable sets at its vertices, each with less than a quarter of the
volume.  Then their mod 2 sum is null. -/
theorem symmDiff_fillings_ae_empty {E₀ E₁ E₂ E₃ Q₁ Q₂ Q₃ Q₄ : Set P} (h₀ : MeasurableSet E₀)
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (h₃ : MeasurableSet E₃)
    (q₁ : IsFilling μ E₀ E₁ Q₁) (q₂ : IsFilling μ E₁ E₂ Q₂) (q₃ : IsFilling μ E₂ E₃ Q₃)
    (q₄ : IsFilling μ E₃ E₀ Q₄) (s₁ : 4 * μ Q₁ < μ univ) (s₂ : 4 * μ Q₂ < μ univ)
    (s₃ : 4 * μ Q₃ < μ univ) (s₄ : 4 * μ Q₄ < μ univ) : μ (Q₁ ∆ Q₂ ∆ Q₃ ∆ Q₄) = 0 := by
  rw [group_four_deltas]
  have q₁₂ := compose_fillings μ q₁ q₂
  have q₃₄ := compose_fillings μ q₃ q₄
  have qcycle := compose_fillings μ q₁₂ q₃₄
  have hbound :
      μ ((Q₁ ∆ Q₂) ∆ (Q₃ ∆ Q₄)) ≤
        (μ Q₁ + μ Q₂) + (μ Q₃ + μ Q₄) :=
    le_trans (measure_delta_le μ (Q₁ ∆ Q₂) (Q₃ ∆ Q₄))
      (add_le_add (measure_delta_le μ Q₁ Q₂) (measure_delta_le μ Q₃ Q₄))
  have hsum : (μ Q₁ + μ Q₂) + (μ Q₃ + μ Q₄) < μ univ :=
    sum_lt_of_twice_lt (twice_sum_lt_of_four_lt s₁ s₂)
      (twice_sum_lt_of_four_lt s₃ s₄)
  exact self_filling_null μ qcycle (lt_of_le_of_lt hbound hsum)

end FreeBoundaryYau
