-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Connection
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The relative perimeter

Section 4.2.  The relative perimeter `Per(E; U)` of a measurable set `E` in an open set `U` of a
Riemannian manifold, by De Giorgi's definition: the supremum of the integrals of `div X` over `E`, over all
smooth fields `X` with `|X| ≤ 1` and compact support in the part of `U` in the interior of the manifold.  The
boundary of the manifold is free, as in the paper.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

theorem IsTestField.mono {U V : Set M} (hUV : U ⊆ V) {X : Field n M} (hX : IsTestField U X) :
    IsTestField V X := by
  obtain ⟨h1, ⟨C, hC, hCc, hC0⟩, h2⟩ := hX
  exact ⟨h1, ⟨C, fun y hy => ⟨hUV (hC hy).1, (hC hy).2⟩, hCc, hC0⟩, h2⟩

theorem FieldSmoothOn.at_univ {X : Field n M} (hX : FieldSmoothOn ∞ X univ) (x : M) :
    FieldSmoothAt ∞ X x := hX.at isOpen_univ (mem_univ x)

theorem divergence_add {X Y : Field n M} (hX : FieldSmoothOn ∞ X univ) (hY : FieldSmoothOn ∞ Y univ)
    (x : M) : divergence (fun y => X y + Y y) x = divergence X x + divergence Y x := by
  unfold divergence divAlong
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nabla_add (hX.at_univ x) (hY.at_univ x), inner_add_left]

theorem divergence_eq_zero {X : Field n M} {x : M} (h : ∀ᶠ y in 𝓝 x, X y = 0) :
    divergence X x = 0 := by
  unfold divergence divAlong
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [nabla_eq_zero h, inner_zero_left]

theorem fieldSmoothOn_neg {X : Field n M} (hX : FieldSmoothOn ∞ X univ) :
    FieldSmoothOn ∞ (fun y => -X y) univ := by
  intro x hx
  exact (ContMDiffAt.neg_section (hX.at_univ x)).contMDiffWithinAt

theorem divergence_neg {X : Field n M} (hX : FieldSmoothOn ∞ X univ) (x : M) :
    divergence (fun y => -X y) x = -divergence X x := by
  have h := divergence_add hX (fieldSmoothOn_neg hX) x
  have h0 : divergence (fun y => X y + -X y) x = 0 :=
    divergence_eq_zero (Eventually.of_forall fun y => add_neg_cancel (X y))
  linarith

theorem continuous_divergence {X : Field n M} (hX : FieldSmoothOn ∞ X univ) :
    Continuous (divergence X) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, e, hU, hxU, hesm, heon⟩ := exists_orthonormal_frame (n := n) x
  have hcont : ContinuousAt (fun z => ∑ i, inner ℝ (nabla X z (e i z)) (e i z)) x :=
    tendsto_finsetSum _ fun i _ =>
      (contMDiffAt_nabla_inner hU (hesm i) (hesm i) (fun y _ => hX.at_univ y) hxU).continuousAt
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with z hz
  exact divAlong_top (heon z hz)

/-- The divergence of a test field vanishes outside a compact subset of `U`, and it is bounded. -/
theorem IsTestField.exists_bound {U : Set M} {X : Field n M} (hX : IsTestField U X) :
    ∃ C ⊆ U, IsCompact C ∧ (∀ y ∉ C, divergence X y = 0) ∧ ∃ B, 0 ≤ B ∧ ∀ y, |divergence X y| ≤ B := by
  obtain ⟨hs, ⟨C, hCU, hC, hC0⟩, -⟩ := hX
  have h0 : ∀ y ∉ C, divergence X y = 0 := fun y hy =>
    divergence_eq_zero (by filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz using hC0 z hz)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (continuous_divergence hs).continuousOn
  refine ⟨C, fun y hy => (hCU hy).1, hC, h0, max B 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ C
  · exact (hB y hy).trans (le_max_left _ _)
  · rw [h0 y hy, abs_zero]; exact le_max_right _ _

variable [MeasurableSpace M] [BorelSpace M]

theorem perimeter_mono {E U V : Set M} (hUV : U ⊆ V) : perimeter n E U ≤ perimeter n E V :=
  iSup₂_le fun X hX => le_iSup₂_of_le X (hX.mono hUV) le_rfl

theorem isTestField_zero (U : Set M) : IsTestField U (fun _ => 0 : Field n M) := by
  refine ⟨fun x _ => ?_, ⟨∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩, fun y => by simp⟩
  exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (n + 1)) : M → Type _)).contMDiffAt.contMDiffWithinAt

variable [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)]

theorem IsTestField.integrable {U : Set M} {X : Field n M} (hX : IsTestField U X) :
    Integrable (divergence X) μHE[n + 1] := by
  obtain ⟨C, -, hC, h0, -⟩ := hX.exists_bound
  exact (continuous_divergence hX.1).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hC h0)

/-- **The perimeter is superadditive** in the region: for disjoint `U, V ⊆ W` the perimeters of `E` in `U` and in `V` add up to at most the
perimeter of `E` in `W`.  The volume is finite on compact sets here, as it is for
the Riemannian distance (`isFiniteMeasureOnCompacts_volume`). -/
theorem perimeter_add_le {E U V W : Set M} (hd : Disjoint U V) (hU : U ⊆ W) (hV : V ⊆ W) :
    perimeter n E U + perimeter n E V ≤ perimeter n E W := by
  refine ENNReal.biSup_add_biSup_le' ⟨_, isTestField_zero U⟩ ⟨_, isTestField_zero V⟩
    fun X hX Y hY => ?_
  rcases le_total (∫ x in E, divergence X x ∂μHE[n + 1]) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, zero_add]
    exact le_iSup₂_of_le Y (hY.mono hV) le_rfl
  rcases le_total (∫ x in E, divergence Y x ∂μHE[n + 1]) 0 with h' | h'
  · rw [ENNReal.ofReal_of_nonpos h', add_zero]
    exact le_iSup₂_of_le X (hX.mono hU) le_rfl
  have hXY : IsTestField W (fun y => X y + Y y : Field n M) := by
    obtain ⟨hXs, ⟨C, hCU, hC, hC0⟩, hX1⟩ := hX
    obtain ⟨hYs, ⟨D, hDV, hD, hD0⟩, hY1⟩ := hY
    refine ⟨fun x _ => (ContMDiffAt.add_section (hXs.at_univ x) (hYs.at_univ x)).contMDiffWithinAt,
      ⟨C ∪ D, union_subset (fun y hy => ⟨hU (hCU hy).1, (hCU hy).2⟩)
        (fun y hy => ⟨hV (hDV hy).1, (hDV hy).2⟩), hC.union hD, fun y hy => ?_⟩, fun y => ?_⟩
    · beta_reduce
      rw [hC0 y fun h => hy (Or.inl h), hD0 y fun h => hy (Or.inr h), add_zero]
    · beta_reduce
      by_cases hy : y ∈ C
      · rw [hD0 y fun h => (hd.le_bot ⟨(hCU hy).1, (hDV h).1⟩).elim, add_zero]
        exact hX1 y
      · rw [hC0 y hy, zero_add]
        exact hY1 y
  refine le_iSup₂_of_le _ hXY ?_
  rw [← ENNReal.ofReal_add h h', ← integral_add hX.integrable.integrableOn hY.integrable.integrableOn]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun x => (divergence_add hX.1 hY.1 x).symm)

/-- The perimeter of the complement of a measurable set in `U` is at most the perimeter of the set, if the
divergence theorem holds in `U`.  `perimeter_le_of_compl` is the statement without this hypothesis. -/
theorem perimeter_le_of_compl_of_divergence {E F U : Set M} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hU : MeasurableSet U) (hdiv : ∀ X : Field n M, IsTestField U X → ∫ x, divergence X x ∂μHE[n + 1] = 0)
    (hEF : (F ∩ U : Set M) =ᵐ[μHE[n + 1]] (U \ E : Set M)) : perimeter n F U ≤ perimeter n E U := by
  refine iSup₂_le fun X hX => ?_
  have hneg : IsTestField U (fun y => -X y : Field n M) := by
    obtain ⟨hXs, ⟨C, hCU, hC, hC0⟩, hX1⟩ := hX
    exact ⟨fieldSmoothOn_neg hXs, ⟨C, hCU, hC, fun y hy => by beta_reduce; rw [hC0 y hy, neg_zero]⟩,
      fun y => by beta_reduce; rw [norm_neg]; exact hX1 y⟩
  refine le_iSup₂_of_le _ hneg (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  obtain ⟨C, hCU, -, h0, -⟩ := hX.exists_bound
  have hint := hX.integrable
  have hoff : ∀ {A : Set M}, MeasurableSet A →
      ∫ x in A, divergence X x ∂μHE[n + 1] = ∫ x in A ∩ U, divergence X x ∂μHE[n + 1] := fun {A} hA =>
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hA inter_subset_left fun x hx =>
      h0 x fun h => hx.2 ⟨hx.1, hCU h⟩
  have h1 : ∫ x in F, divergence X x ∂μHE[n + 1] = ∫ x in U \ E, divergence X x ∂μHE[n + 1] := by
    rw [hoff hF, setIntegral_congr_set hEF]
  have h2 : ∫ x in U, divergence X x ∂μHE[n + 1] = 0 := by
    rw [← hdiv X hX, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      h0 x fun h => hx (hCU h)]
  have h3 := integral_inter_add_sdiff (μ := μHE[n + 1]) (f := divergence X) (s := U) hE
    hint.integrableOn
  have h4 : ∫ x in E, divergence X x ∂μHE[n + 1] = ∫ x in U ∩ E, divergence X x ∂μHE[n + 1] := by
    rw [hoff hE, inter_comm]
  rw [h1]
  have h5 : ∫ x in E, divergence (fun y => -X y) x ∂μHE[n + 1] =
      -∫ x in E, divergence X x ∂μHE[n + 1] := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => divergence_neg hX.1 x)
  rw [h5, h4]
  linarith

/-- The integral of the divergence depends continuously on the set, in the sense of volume. -/
theorem tendsto_integral_divergence {Y : Type*} [TopologicalSpace Y] {U : Set M}
    (hU : MeasurableSet U) {E : Y → Set M} (hE : ∀ y, MeasurableSet (E y)) {y₀ : Y}
    (hcont : Tendsto (fun y => (μHE[n + 1] : Measure M) (symmDiff (E y) (E y₀) ∩ U)) (𝓝 y₀) (𝓝 0))
    {X : Field n M} (hX : IsTestField U X) :
    Tendsto (fun y => ∫ x in E y, divergence X x ∂μHE[n + 1]) (𝓝 y₀)
      (𝓝 (∫ x in E y₀, divergence X x ∂μHE[n + 1])) := by
  obtain ⟨C, hCU, -, h0, B, hB, hBd⟩ := hX.exists_bound
  have hint := hX.integrable
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hreal : Tendsto (fun y => B * ((μHE[n + 1] : Measure M) (symmDiff (E y) (E y₀) ∩ U)).toReal)
      (𝓝 y₀) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hcont).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hcont.eventually (gt_mem_nhds (zero_lt_one (α := ℝ≥0∞)))] with y hy
  have hS : MeasurableSet (symmDiff (E y) (E y₀) ∩ U) := ((hE y).symmDiff (hE y₀)).inter hU
  rw [← integral_indicator (hE y), ← integral_indicator (hE y₀),
    ← integral_sub (hint.indicator (hE y)) (hint.indicator (hE y₀))]
  have hle : ∀ x, ‖(E y).indicator (divergence X) x - (E y₀).indicator (divergence X) x‖ ≤
      (symmDiff (E y) (E y₀) ∩ U).indicator (fun _ => B) x := by
    intro x
    by_cases hxU : x ∈ U
    · by_cases h1 : x ∈ E y <;> by_cases h2 : x ∈ E y₀ <;>
        simp [indicator, h1, h2, hxU, mem_symmDiff, hBd x]
    · have hx : divergence X x = 0 := h0 x fun h => hxU (hCU h)
      simp [indicator, hx, hxU]
  calc ‖∫ x, ((E y).indicator (divergence X) x - (E y₀).indicator (divergence X) x) ∂μHE[n + 1]‖
      ≤ ∫ x, (symmDiff (E y) (E y₀) ∩ U).indicator (fun _ => B) x ∂μHE[n + 1] :=
        norm_integral_le_of_norm_le
          ((integrable_indicator_iff hS).2 (integrableOn_const (hy.trans ENNReal.one_lt_top).ne))
          (Eventually.of_forall hle)
    _ = B * ((μHE[n + 1] : Measure M) (symmDiff (E y) (E y₀) ∩ U)).toReal := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
        rfl

/-- **Lower semicontinuity**: along a family that is continuous in volume, the members with perimeter at
most `w` form a closed set.  The volume is finite on compact sets. -/
theorem isClosed_perimeter_le {Y : Type*} [TopologicalSpace Y] {U : Set M} (hU : MeasurableSet U)
    {E : Y → Set M} (hE : ∀ y, MeasurableSet (E y))
    (hcont : ∀ y₀, Tendsto (fun y => (μHE[n + 1] : Measure M) (symmDiff (E y) (E y₀) ∩ U)) (𝓝 y₀) (𝓝 0))
    (w : ℝ≥0∞) : IsClosed {y | perimeter n (E y) U ≤ w} := by
  have h : {y | perimeter n (E y) U ≤ w} = ⋂ (X : Field n M) (_ : IsTestField U X),
      {y | ENNReal.ofReal (∫ x in E y, divergence X x ∂μHE[n + 1]) ≤ w} := by
    ext y
    simp only [perimeter, iSup_le_iff, mem_iInter, mem_ofPred_eq]
  rw [h]
  refine isClosed_iInter fun X => isClosed_iInter fun hX => ?_
  refine isClosed_le (ENNReal.continuous_ofReal.comp ?_) continuous_const
  exact continuous_iff_continuousAt.2 fun y₀ => tendsto_integral_divergence hU hE (hcont y₀) hX

end FreeBoundaryYau
