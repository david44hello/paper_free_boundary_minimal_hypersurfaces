-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Perimeter
public import FreeBoundaryYau.CupPower

/-!
# The widths and the Lusternik-Schnirelmann inequality

Sections 4.2 and 5.  The `p`-width of an open set `U` is defined with families of sets of finite
perimeter: a `p`-sweepout is a family `E` over the double cover `X` of a parameter space, continuous in
volume, that takes the two points of each orbit to complementary sets, without concentration of mass, such
that the `p`-th power of the class of the double cover is not zero.  This is the description of the
relative cycles by phases in Section 4.2.  The parameter spaces are all compact metric spaces with a free
involution, and not only cubical complexes.

The main theorem is the inequality `ω_p(U₁) + J(U₂) ≤ ω_{p + 1}(U)` in the proof of Proposition 5.2, where
`U₁` and `U₂` are disjoint and `J(U₂)` is the least perimeter that divides `U₂` into halves.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

variable {n}

/-- Complementary sets in `U` are complementary in every smaller set. -/
theorem compl_ae_restrict {μ : Measure M} {U V E F : Set M} (hVU : V ⊆ U)
    (h : (F ∩ U : Set M) =ᵐ[μ] (U \ E : Set M)) : (F ∩ V : Set M) =ᵐ[μ] (V \ E : Set M) := by
  filter_upwards [h.mem_iff] with x hx
  refine ⟨fun h1 => ⟨h1.2, (hx.1 ⟨h1.1, hVU h1.2⟩).2⟩, fun h1 => ⟨(hx.2 ⟨hVU h1.1, h1.2⟩).1, h1.1⟩⟩

/-- Restriction of a sweepout to a smaller set and to a closed invariant set of parameters. -/
theorem IsSweepout.restrict {p q : ℕ} {X : Type} [MetricSpace X] {U V : Set M} (hVU : V ⊆ U)
    {τ : X → X} {E : X → Set M} (h : IsSweepout n p U τ E) {A : Set X} (hAτ : ∀ x ∈ A, τ x ∈ A)
    (hA : ¬ CupPowerVanishes (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) q) :
    IsSweepout n q V (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) (fun x : A => E x) where
  continuous_involution := (h.continuous_involution.comp continuous_subtypeVal).subtype_mk _
  involutive x := Subtype.ext (h.involutive x)
  free x hx := h.free x (congrArg Subtype.val hx)
  measurable x := h.measurable x
  odd x := compl_ae_restrict hVU (h.odd x)
  continuous x := by
    have h1 := (h.continuous x).comp (continuous_subtypeVal.tendsto x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun y => measure_mono (inter_subset_inter_right _ hVU)
  no_concentration ε hε := by
    obtain ⟨r, hr, h1⟩ := h.no_concentration ε hε
    exact ⟨r, hr, fun x z => (perimeter_mono (inter_subset_inter_left _ hVU)).trans (h1 x z)⟩
  detects := hA

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The volume of the part of `E x` in `V` depends continuously on the parameter. -/
theorem continuous_volume {X : Type} [TopologicalSpace X] {V : Set M}
    (hfin : (μHE[n + 1] : Measure M) V ≠ ⊤) {E : X → Set M}
    (hcont : ∀ x, Tendsto (fun y => (μHE[n + 1] : Measure M) (symmDiff (E y) (E x) ∩ V)) (𝓝 x) (𝓝 0)) :
    Continuous fun x => ((μHE[n + 1] : Measure M) (E x ∩ V)).toReal := by
  set μ : Measure M := μHE[n + 1]
  have hf : ∀ S : Set M, μ (S ∩ V) ≠ ⊤ := fun S => ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
  have hle : ∀ x y, (μ (E x ∩ V)).toReal ≤ (μ (E y ∩ V)).toReal + (μ (symmDiff (E y) (E x) ∩ V)).toReal := by
    intro x y
    rw [← ENNReal.toReal_add (hf _) (hf _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf _, hf _⟩) ((measure_mono ?_).trans (measure_union_le _ _))
    rintro z ⟨hz, hzV⟩
    by_cases h : z ∈ E y
    · exact Or.inl ⟨h, hzV⟩
    · exact Or.inr ⟨Or.inr ⟨hz, h⟩, hzV⟩
  rw [continuous_iff_continuousAt]
  intro x
  have h0 : Tendsto (fun y => (μ (symmDiff (E y) (E x) ∩ V)).toReal) (𝓝 x) (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcont x)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h0)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := hle x y
  have h2 := hle y x
  rw [symmDiff_comm] at h2
  constructor <;> linarith

/-- **Phases with less than half of the volume.**  Where the perimeter in `V` is below `J(V)`, the phase
does not contain half of the volume of `V`, and this tells the two phases apart. -/
theorem exists_open_label {p : ℕ} {X : Type} [MetricSpace X] {U V : Set M} (hVU : V ⊆ U)
    (hfin : (μHE[n + 1] : Measure M) V ≠ ⊤) {τ : X → X} {E : X → Set M}
    (h : IsSweepout n p U τ E) :
    ∃ (O : Set X) (l : X → ZMod 2), IsOpen O ∧ (∀ x ∈ O, τ x ∈ O) ∧ (∀ x ∈ O, l (τ x) = l x + 1) ∧
      (∀ x ∈ O, ∀ᶠ y in 𝓝 x, l y = l x) ∧ ∀ x, perimeter n (E x) V < halfPerimeter n V → x ∈ O := by
  classical
  set μ : Measure M := μHE[n + 1] with hμ
  let v : X → ℝ := fun x => (μ (E x ∩ V)).toReal
  let T : ℝ := (μ V).toReal
  have hv : Continuous v := continuous_volume hfin fun x =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.continuous x) (fun _ => zero_le)
      fun y => measure_mono (inter_subset_inter_right _ hVU)
  have hodd : ∀ x, v (τ x) = T - v x := by
    intro x
    have h1 : μ (E (τ x) ∩ V) = μ (V \ E x) := measure_congr (compl_ae_restrict hVU (h.odd x))
    have h5 : μ (V ∩ E x) + μ (V \ E x) = μ V := measure_inter_add_sdiff V (h.measurable x)
    have h6 : T = v x + v (τ x) := by
      simp only [T, v, h1]
      rw [← h5, ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
        (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)), inter_comm]
    linarith
  refine ⟨{x | v x ≠ T / 2}, fun x => if v x < T / 2 then 0 else 1, isOpen_ne_fun hv continuous_const,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hhalf => ?_⟩
  · intro h1
    apply hx
    rw [hodd] at h1
    linarith
  · beta_reduce
    rcases lt_or_gt_of_ne hx with h1 | h1
    · have h2 : ¬ v (τ x) < T / 2 := by rw [hodd]; linarith
      rw [ite_eq_left h1, ite_eq_right h2, zero_add]
    · have h2 : v (τ x) < T / 2 := by rw [hodd]; linarith
      rw [ite_eq_left h2, ite_eq_right (not_lt.2 h1.le)]
      rfl
  · rcases lt_or_gt_of_ne hx with h1 | h1
    · filter_upwards [hv.continuousAt.eventually (gt_mem_nhds h1)] with y hy
      rw [ite_eq_left h1, ite_eq_left hy]
    · filter_upwards [hv.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_lt.2 hy.le)]
  · refine hx.not_ge (sInf_le ⟨E x, h.measurable x, ?_, le_rfl⟩)
    have h1 : μ (E x ∩ V) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
    rw [← ENNReal.toReal_eq_toReal_iff' h1 (ENNReal.div_ne_top hfin two_ne_zero), ENNReal.toReal_div]
    exact hhalf

/-- **The first width**: `J(V) ≤ ω_1(U)` for open sets `V ⊆ U` with `V` of finite volume, and also
`J(V) ≤ ω_{p + 1}(U)`.  The volume is finite on compact sets. -/
theorem halfPerimeter_le_width [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)] {U V : Set M}
    (_hU : IsOpen U) (_hV : IsOpen V) (hVU : V ⊆ U)
    (hfin : (μHE[n + 1] : Measure M) V ≠ ⊤) (p : ℕ) : halfPerimeter n V ≤ width n (p + 1) U := by
  refine le_sInf ?_
  rintro c ⟨X, _, _, τ, E, hE, hc⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨O, l, -, -, hl, hlc, hO⟩ := exists_open_label hVU hfin hE
  have hall : ∀ x, x ∈ O := fun x => hO x (((perimeter_mono hVU).trans (hc x)).trans_lt hlt)
  exact hE.detects (cupPowerVanishes_of_label (fun x => hl x (hall x)) (fun x => hlc x (hall x)) p)

variable [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)]

/-- Over the closed set of parameters where the perimeter in `V` is at most `w < ω_p(V)`, the `p`-th power
of the class of the double cover vanishes. -/
theorem cupPowerVanishes_sublevel {p q : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] {U V : Set M}
    (hV : MeasurableSet V) (hVU : V ⊆ U) (hdiv : DivergenceTheoremOn n V) {τ : X → X} {E : X → Set M}
    (h : IsSweepout n p U τ E) {w : ℝ≥0∞} (hw : w < width n q V) :
    ∃ (A : Set X) (hAτ : ∀ x ∈ A, τ x ∈ A), IsClosed A ∧ (∀ x, perimeter n (E x) V ≤ w → x ∈ A) ∧
      CupPowerVanishes (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) q := by
  have hcont : ∀ x, Tendsto (fun y => (μHE[n + 1] : Measure M) (symmDiff (E y) (E x) ∩ V)) (𝓝 x) (𝓝 0) :=
    fun x => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.continuous x)
      (fun _ => zero_le) fun y => measure_mono (inter_subset_inter_right _ hVU)
  have hodd : ∀ x, (E (τ x) ∩ V : Set M) =ᵐ[μHE[n + 1]] (V \ E x : Set M) := fun x =>
    compl_ae_restrict hVU (h.odd x)
  have hAτ : ∀ x ∈ {x | perimeter n (E x) V ≤ w}, τ x ∈ {x | perimeter n (E x) V ≤ w} := fun x hx =>
    (perimeter_le_of_compl (h.measurable x) (h.measurable _) hV hdiv (hodd x)).trans hx
  have hclosed : IsClosed {x | perimeter n (E x) V ≤ w} := isClosed_perimeter_le hV h.measurable hcont w
  refine ⟨_, hAτ, hclosed, fun x hx => hx, ?_⟩
  by_contra hne
  refine hw.not_ge (sInf_le ⟨{x | perimeter n (E x) V ≤ w}, inferInstance,
    isCompact_iff_compactSpace.1 hclosed.isCompact, _, _, h.restrict hVU hAτ hne, fun x => x.2⟩)

/-- **The Lusternik-Schnirelmann inequality** in the proof of Proposition 5.2, `p ≥ 1`: let `U₁` and `U₂` be
disjoint open subsets of the open set `U`, let `U₂` have finite volume and let the divergence theorem hold in
`U₁`.  Then the widths satisfy `ω_p(U₁) + J(U₂) ≤ ω_{p + 1}(U)`.  The volume is finite on compact sets, as it is
for the Riemannian distance (`isFiniteMeasureOnCompacts_volume`). -/
theorem width_add_halfPerimeter_le {p : ℕ} (hp : 1 ≤ p) {U U₁ U₂ : Set M} (hU : IsOpen U) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (h₁ : U₁ ⊆ U) (h₂ : U₂ ⊆ U) (hd : Disjoint U₁ U₂)
    (hfin : (μHE[n + 1] : Measure M) U₂ ≠ ⊤) (hdiv : DivergenceTheoremOn n U₁) :
    width n p U₁ + halfPerimeter n U₂ ≤ width n (p + 1) U := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  refine le_sInf ?_
  rintro c ⟨X, _, _, τ, E, hE, hc⟩
  by_contra hlt
  rw [not_le] at hlt
  -- the contradiction from a level `w` below the width such that the two sets cover the parameters
  have key : ∀ w < width n (q + 1) U₁,
      (∀ x, perimeter n (E x) U₁ ≤ w ∨ perimeter n (E x) U₂ < halfPerimeter n U₂) → False := by
    intro w hw hcov
    obtain ⟨A, hAτ, hA, hAw, hvan⟩ := cupPowerVanishes_sublevel hU₁.measurableSet h₁ hdiv hE hw
    obtain ⟨O, l, hO, hOτ, hl, hlc, hOw⟩ := exists_open_label h₂ hfin hE
    exact hE.detects (cupPowerVanishes_of_union hE.continuous_involution hE.involutive hE.free hA hAτ
      hO hOτ (fun x => (hcov x).imp (hAw x) (hOw x)) hl hlc hvan)
  have hJ : halfPerimeter n U₂ ≤ c := (halfPerimeter_le_width hU hU₂ h₂ hfin (q + 1)).trans
    (sInf_le ⟨X, _, ‹_›, τ, E, hE, hc⟩)
  have hW : width n (q + 1) U₁ ≤ c := by
    by_contra hcW
    exact key c (not_le.1 hcW) fun x => Or.inl ((perimeter_mono h₁).trans (hc x))
  rcases eq_or_ne (width n (q + 1) U₁) 0 with h0 | h0
  · rw [h0, zero_add] at hlt
    exact hlt.not_ge hJ
  rcases eq_or_ne (halfPerimeter n U₂) 0 with h0' | h0'
  · rw [h0', add_zero] at hlt
    exact hlt.not_ge hW
  obtain ⟨w, hw, j, hj, hwj⟩ := ENNReal.exists_lt_add_of_lt_add hlt h0 h0'
  refine key w hw fun x => ?_
  by_contra hcon
  rw [not_or, not_le, not_lt] at hcon
  have h3 : w + j ≤ c := (add_le_add hcon.1.le (hj.le.trans hcon.2)).trans
    ((perimeter_add_le hd h₁ h₂).trans (hc x))
  exact hwj.not_ge h3

/-- The widths are monotone in the open set. -/
theorem width_mono {p : ℕ} {U V : Set M} (hVU : V ⊆ U) : width n p V ≤ width n p U := by
  refine le_sInf ?_
  rintro c ⟨X, _, _, τ, E, hE, hc⟩
  refine sInf_le ⟨X, _, ‹_›, τ, E, ?_, fun x => (perimeter_mono hVU).trans (hc x)⟩
  exact { hE with
    odd := fun x => compl_ae_restrict hVU (hE.odd x)
    continuous := fun x => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hE.continuous x) (fun _ => zero_le) fun y => measure_mono (inter_subset_inter_right _ hVU)
    no_concentration := fun ε hε => by
      obtain ⟨r, hr, h1⟩ := hE.no_concentration ε hε
      exact ⟨r, hr, fun x z => (perimeter_mono (inter_subset_inter_left _ hVU)).trans (h1 x z)⟩ }

end FreeBoundaryYau
