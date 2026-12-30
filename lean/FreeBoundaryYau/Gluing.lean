-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.PolynomialFamily
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Gluing of phase families

Lemma 4.2 and the upper estimate of Proposition 5.2: the polynomial family along an odd map is odd and
continuous in volume, and two such families can be glued along a measurable partition.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace FreeBoundaryYau

/-- **The polynomial family along an odd map.**  Let the base `Y` have finite area, and let `v` be a continuous map from the double cover `X` with deck
transformation `τ` to the coefficient vectors, with `v x ≠ 0` and `v (τ x) = - v x`.  Then the sets
`{P_{v x} (s + σ) < 0}` of the product end `Y × [0, T]` are complementary at opposite points up to null sets, and
they depend continuously in volume on `x`. -/
theorem polyPhase_odd_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] {p : ℕ} (μ : Measure Y)
    [IsFiniteMeasure μ] {σ : Y → ℝ} (hσ : Measurable σ) (T : ℝ) {τ : X → X} {v : X → Fin (p + 1) → ℝ}
    (hv : Continuous v) (hv0 : ∀ x, v x ≠ 0) (hodd : ∀ x, v (τ x) = -v x) :
    (∀ x, (polyPhase σ T (v (τ x)) : Set (Y × ℝ)) =ᵐ[μ.prod (volume : Measure ℝ)]
      ((univ ×ˢ Icc 0 T) \ polyPhase σ T (v x) : Set (Y × ℝ))) ∧
    ∀ x, Tendsto (fun y => (μ.prod (volume : Measure ℝ))
      (symmDiff (polyPhase σ T (v y)) (polyPhase σ T (v x)))) (𝓝 x) (𝓝 0) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hodd x]
    exact polyPhase_neg_ae_eq μ hσ T (hv0 x)
  · exact (tendsto_volume_polyPhase μ hσ T (hv0 x)).comp (hv.tendsto x)

/-- **Gluing of phase families.**  Let the region `U` be divided by the measurable set `A`.  Let `E` and `F` be
families of measurable sets over the double cover `X` with deck transformation `τ`, such that opposite points
have complementary sets in `U ∩ A`, respectively `U \ A`, up to null sets, and such that the families are
continuous in volume there.  Then the family that is `E x` in `A` and `F x` outside `A` has the same properties
in `U`. -/
theorem glue_phases {X P : Type*} [TopologicalSpace X] [MeasurableSpace P] (μ : Measure P) {τ : X → X}
    {A U : Set P} (hA : MeasurableSet A) {E F : X → Set P} (hE : ∀ x, MeasurableSet (E x))
    (hF : ∀ x, MeasurableSet (F x))
    (hEodd : ∀ x, (E (τ x) ∩ (U ∩ A) : Set P) =ᵐ[μ] ((U ∩ A) \ E x : Set P))
    (hFodd : ∀ x, (F (τ x) ∩ (U \ A) : Set P) =ᵐ[μ] ((U \ A) \ F x : Set P))
    (hEcont : ∀ x, Tendsto (fun y => μ (symmDiff (E y) (E x) ∩ (U ∩ A))) (𝓝 x) (𝓝 0))
    (hFcont : ∀ x, Tendsto (fun y => μ (symmDiff (F y) (F x) ∩ (U \ A))) (𝓝 x) (𝓝 0)) :
    (∀ x, MeasurableSet (E x ∩ A ∪ F x \ A)) ∧
      (∀ x, ((E (τ x) ∩ A ∪ F (τ x) \ A) ∩ U : Set P) =ᵐ[μ] (U \ (E x ∩ A ∪ F x \ A) : Set P)) ∧
      ∀ x, Tendsto (fun y => μ (symmDiff (E y ∩ A ∪ F y \ A) (E x ∩ A ∪ F x \ A) ∩ U)) (𝓝 x) (𝓝 0) := by
  refine ⟨fun x => ((hE x).inter hA).union ((hF x).diff hA), fun x => ?_, fun x => ?_⟩
  · filter_upwards [hEodd x, hFodd x] with q h1 h2
    have h1' : (q ∈ E (τ x) ∩ (U ∩ A)) ↔ q ∈ (U ∩ A) \ E x := h1
    have h2' : (q ∈ F (τ x) ∩ (U \ A)) ↔ q ∈ (U \ A) \ F x := h2
    change (q ∈ (E (τ x) ∩ A ∪ F (τ x) \ A) ∩ U) ↔ (q ∈ U \ (E x ∩ A ∪ F x \ A))
    simp only [mem_inter_iff, Set.mem_sdiff, mem_union] at h1' h2' ⊢
    tauto
  · have hsum : Tendsto (fun y => μ (symmDiff (E y) (E x) ∩ (U ∩ A)) + μ (symmDiff (F y) (F x) ∩ (U \ A)))
        (𝓝 x) (𝓝 0) := by simpa using (hEcont x).add (hFcont x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) fun y => ?_
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    by_cases hqA : q ∈ A
    · refine Or.inl ⟨?_, hq2, hqA⟩
      rcases hq1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(h1.resolve_right fun h => h.2 hqA).1, fun h => h2 (Or.inl ⟨h, hqA⟩)⟩
      · exact Or.inr ⟨(h1.resolve_right fun h => h.2 hqA).1, fun h => h2 (Or.inl ⟨h, hqA⟩)⟩
    · refine Or.inr ⟨?_, hq2, hqA⟩
      rcases hq1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(h1.resolve_left fun h => hqA h.2).1, fun h => h2 (Or.inr ⟨h, hqA⟩)⟩
      · exact Or.inr ⟨(h1.resolve_left fun h => hqA h.2).1, fun h => h2 (Or.inr ⟨h, hqA⟩)⟩

end FreeBoundaryYau
