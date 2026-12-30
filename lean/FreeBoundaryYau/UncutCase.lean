-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Widths
public import FreeBoundaryYau.Isolation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.Topology.Separation.Profinite

/-!
# Exclusion of the uncut case

The case `q = 0` in the proof of Proposition 2.9.  The phases are points of `L¹`, and complementary phases
belong to the same relative cycle.  Near a compact totally disconnected set `T` of phases the double cover
of the cycles by the phases is trivial.  So a `(p + 1)`-sweepout is still a `p`-sweepout away from `T`.  If
all `p`-sweepouts with almost minimal supremum of the perimeters come close to `T`, which is what the min-max
theorem gives for the set `T` of cycles supported on one wall, then `ω_p < ω_{p + 1}`.  Strictly increasing
widths contradict the Weyl bound if there are only finitely many walls.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

section Label

variable {Y : Type*} [MetricSpace Y]

/-- On a compact totally disconnected space with a free continuous involution there is a locally constant
function that tells the two points of each orbit apart. -/
theorem exists_locallyConstant_label {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] {κ : T → T} (hκc : Continuous κ) (hκ : ∀ y, κ (κ y) = y)
    (hfree : ∀ y, κ y ≠ y) :
    ∃ l : T → ZMod 2, (∀ y, ∀ᶠ z in 𝓝 y, l z = l y) ∧ ∀ y, l (κ y) = l y + 1 := by
  classical
  have hclopen : ∀ {W : Set T}, IsClopen W → ∀ y, ∀ᶠ z in 𝓝 y, (z ∈ W ↔ y ∈ W) := by
    intro W hW y
    by_cases hy : y ∈ W
    · filter_upwards [hW.isOpen.mem_nhds hy] with z hz using iff_of_true hz hy
    · filter_upwards [hW.compl.isOpen.mem_nhds hy] with z hz using iff_of_false hz hy
  -- small clopen sets that are disjoint from their images
  have hsmall : ∀ y, ∃ W : Set T, IsClopen W ∧ y ∈ W ∧ ∀ z ∈ W, κ z ∉ W := by
    intro y
    obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := t2_separation (hfree y).symm
    obtain ⟨W, hW, hyW, hWs⟩ := compact_exists_isClopen_in_isOpen
      (hA.inter (hB.preimage hκc)) (show y ∈ A ∩ κ ⁻¹' B from ⟨hyA, hyB⟩)
    exact ⟨W, hW, hyW, fun z hz hz' => (hAB.le_bot ⟨(hWs hz').1, (hWs hz).2⟩).elim⟩
  choose W hW hyW hWfree using hsmall
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun y => (hW y).isOpen)
    fun y _ => mem_iUnion.2 ⟨y, hyW y⟩
  -- one clopen set after the other
  have hstep : ∀ s : Finset T, ∃ l : T → ZMod 2, (∀ y, ∀ᶠ z in 𝓝 y, l z = l y) ∧
      ∀ i ∈ s, ∀ y, (y ∈ W i ∨ κ y ∈ W i) → l (κ y) = l y + 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => Eventually.of_forall fun _ => rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨l, hl, hls⟩ := ih
      refine ⟨fun y => if y ∈ W i then 0 else if κ y ∈ W i then 1 else l y, fun y => ?_, ?_⟩
      · have h2 : ∀ᶠ z in 𝓝 y, (κ z ∈ W i ↔ κ y ∈ W i) :=
          (hκc.tendsto y).eventually (hclopen (hW i) (κ y))
        filter_upwards [hclopen (hW i) y, h2, hl y] with z h1 h2 h3
        simp only [h1, h2, h3]
      · intro j hj y hy
        simp only [hκ]
        by_cases h1 : y ∈ W i
        · simp [h1, hWfree i y h1]
        · by_cases h2 : κ y ∈ W i
          · simp only [h1, h2, ite_true, ite_false]
            rfl
          · simp only [h1, h2, ite_false]
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact (hy.elim h1 h2).elim
            · exact hls j hj y hy
  obtain ⟨l, hl, hls⟩ := hstep t
  refine ⟨l, hl, fun y => ?_⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact hls i hi y (Or.inl hyi)

/-- **The double cover is trivial near a compact totally disconnected set.**  Let `κ` be an isometric
involution of `Y` without fixed points on the compact totally disconnected invariant set `T`.  Then the two
points of the orbits near `T` can be told apart by a function that is constant at a small scale. -/
theorem exists_label_near {κ : Y → Y} (hκ : ∀ y, κ (κ y) = y) (hiso : Isometry κ) {T : Set Y}
    (hT : IsCompact T) (hT' : IsTotallyDisconnected T) (hκT : ∀ y ∈ T, κ y ∈ T)
    (hfree : ∀ y ∈ T, κ y ≠ y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ l : Y → ZMod 2, (∀ y ∈ thickening ε T, l (κ y) = l y + 1) ∧
      ∀ y ∈ thickening ε T, ∀ z ∈ thickening ε T, dist y z < ε → l y = l z := by
  classical
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have : TotallyDisconnectedSpace T := totallyDisconnectedSpace_subtype_iff.2 hT'
  obtain ⟨l, hl, hodd⟩ := exists_locallyConstant_label (T := T) (κ := fun y => ⟨κ y, hκT y y.2⟩)
    ((hiso.continuous.comp continuous_subtypeVal).subtype_mk _) (fun y => Subtype.ext (hκ y))
    (fun y h => hfree y y.2 (congrArg Subtype.val h))
  -- the function is constant at some scale `ε₁`
  let f : T → ℝ := fun y => if l y = 0 then 0 else 1
  have hf : Continuous f := continuous_iff_continuousAt.2 fun y =>
    (continuousAt_const (y := f y)).congr (by
      filter_upwards [hl y] with z hz
      simp only [f, hz])
  obtain ⟨ε₁, hε₁, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) 1 one_pos
  have h01 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have hconst : ∀ y z : T, dist y z < ε₁ → l y = l z := by
    intro y z hyz
    have h1 := hunif hyz
    refine h01 _ _ ?_
    by_contra hne
    by_cases h2 : l y = 0 <;> by_cases h3 : l z = 0 <;>
      simp [f, h2, h3, Real.dist_eq] at h1 hne
  have hnear : ∀ y ∈ thickening (ε₁ / 3) T, ∃ t : T, dist y t < ε₁ / 3 := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := mem_thickening_iff.1 hy
    exact ⟨⟨t, ht⟩, hyt⟩
  let t : Y → Option T := fun y => if h : y ∈ thickening (ε₁ / 3) T then some (hnear y h).choose else none
  have ht : ∀ y ∈ thickening (ε₁ / 3) T, ∃ s : T, t y = some s ∧ dist y s < ε₁ / 3 := fun y hy =>
    ⟨(hnear y hy).choose, by simp only [t, hy, dite_true], (hnear y hy).choose_spec⟩
  refine ⟨ε₁ / 3, by positivity, fun y => (t y).elim 0 l, fun y hy => ?_, fun y hy z hz hyz => ?_⟩
  · obtain ⟨s, hs, hys⟩ := ht y hy
    have hκy : κ y ∈ thickening (ε₁ / 3) T :=
      mem_thickening_iff.2 ⟨κ s, hκT s s.2, by rw [hiso.dist_eq]; exact hys⟩
    obtain ⟨s', hs', hys'⟩ := ht (κ y) hκy
    simp only [hs, hs', Option.elim]
    rw [← hodd s]
    refine hconst _ _ ?_
    have h1 : dist (s' : Y) (κ s) ≤ dist (κ y) s' + dist (κ y) (κ s) := dist_triangle_left _ _ _
    rw [hiso.dist_eq] at h1
    change dist (s' : Y) (κ s) < ε₁
    linarith
  · obtain ⟨s, hs, hys⟩ := ht y hy
    obtain ⟨s', hs', hzs'⟩ := ht z hz
    simp only [hs, hs', Option.elim]
    refine hconst _ _ ?_
    have h1 : dist (s : Y) s' ≤ dist y s + dist y s' := dist_triangle_left _ _ _
    have h2 : dist y (s' : Y) ≤ dist y z + dist z s' := dist_triangle _ _ _
    change dist (s : Y) s' < ε₁
    linarith

end Label

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [MeasurableSpace M] [BorelSpace M]

variable {n}

theorem phase_ae {U E : Set M} (hE : MeasurableSet E) (hU : (μHE[n + 1] : Measure M) U ≠ ⊤) :
    phase n U E =ᵐ[(μHE[n + 1] : Measure M).restrict U] E.indicator fun _ => (1 : ℝ) := by
  have h : MeasurableSet E ∧ (μHE[n + 1] : Measure M).restrict U E ≠ ⊤ :=
    ⟨hE, ne_top_of_le_ne_top hU ((measure_mono (subset_univ E)).trans_eq (Measure.restrict_apply_univ U))⟩
  rw [phase, dite_eq_left h]
  exact indicatorConstLp_coeFn

/-- The distance of two phases is the volume of their symmetric difference in `U`. -/
theorem dist_phase {U E F : Set M} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hU : (μHE[n + 1] : Measure M) U ≠ ⊤) :
    dist (phase n U E) (phase n U F) = ((μHE[n + 1] : Measure M) (symmDiff E F ∩ U)).toReal := by
  have hS : MeasurableSet (symmDiff E F) := hE.symmDiff hF
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have h1 : ∀ᵐ x ∂((μHE[n + 1] : Measure M).restrict U), ‖(phase n U E - phase n U F) x‖ =
      (symmDiff E F).indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_sub (phase n U E) (phase n U F), phase_ae hE hU, phase_ae hF hU]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases hxE : x ∈ E <;> by_cases hxF : x ∈ F <;> simp [indicator, mem_symmDiff, hxE, hxF]
  rw [integral_congr_ae h1, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply hS]

/-- Complementary sets have complementary phases. -/
theorem phase_compl {U E F : Set M} (hUm : MeasurableSet U) (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hU : (μHE[n + 1] : Measure M) U ≠ ⊤)
    (h : (F ∩ U : Set M) =ᵐ[μHE[n + 1]] (U \ E : Set M)) :
    phase n U F = phase n U univ - phase n U E := by
  refine Lp.ext ?_
  have h0 : ∀ᵐ x ∂((μHE[n + 1] : Measure M).restrict U), (x ∈ F ↔ x ∉ E) := by
    rw [ae_restrict_iff' hUm]
    filter_upwards [h.mem_iff] with x hx hxU
    exact ⟨fun hxF => (hx.1 ⟨hxF, hxU⟩).2, fun hxE => (hx.2 ⟨hxU, hxE⟩).1⟩
  filter_upwards [Lp.coeFn_sub (phase n U univ) (phase n U E), phase_ae hE hU, phase_ae hF hU,
    phase_ae MeasurableSet.univ hU, h0] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  by_cases hxE : x ∈ E <;> simp [indicator, hxE, h5]

/-- A phase is not its own complement if `U` has positive volume. -/
theorem phase_ne_compl {U E : Set M} (hE : MeasurableSet E) (hU : (μHE[n + 1] : Measure M) U ≠ ⊤)
    (hU0 : (μHE[n + 1] : Measure M) U ≠ 0) : phase n U univ - phase n U E ≠ phase n U E := by
  intro h
  have h1 : ∀ᵐ _x ∂((μHE[n + 1] : Measure M).restrict U), False := by
    filter_upwards [Lp.coeFn_sub (phase n U univ) (phase n U E), phase_ae hE hU,
      phase_ae MeasurableSet.univ hU] with x h1 h2 h3
    rw [h, Pi.sub_apply, h2, h3] at h1
    by_cases hxE : x ∈ E <;> simp [indicator, hxE] at h1
  rw [ae_iff] at h1
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h1
  exact hU0 h1

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **A sweepout survives away from a compact totally disconnected set of phases.**  Let `U` have finite positive
volume, and let `T` be a compact totally disconnected set of phases that contains `1 - f` with `f`.  There is
`ε > 0`, which depends only on `T`, such that every `(p + 1)`-sweepout, `p ≥ 1`, with a compact parameter space
is a `p`-sweepout over a closed invariant set of parameters where the phases have distance at least `ε`
from `T`. -/
theorem exists_sweepout_away {U : Set M} (hUm : MeasurableSet U) (hU : (μHE[n + 1] : Measure M) U ≠ ⊤)
    (hU0 : (μHE[n + 1] : Measure M) U ≠ 0) {T : Set (Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U))}
    (hT : IsCompact T) (hT' : IsTotallyDisconnected T)
    (hTph : ∀ f ∈ T, ∃ E, MeasurableSet E ∧ f = phase n U E)
    (hTc : ∀ f ∈ T, phase n U univ - f ∈ T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X)
      (E : X → Set M), IsSweepout n (q + 2) U τ E →
      ∃ (A : Set X) (hAτ : ∀ x ∈ A, τ x ∈ A), IsClosed A ∧
        (∀ x ∈ A, phase n U (E x) ∉ thickening ε T) ∧
        IsSweepout n (q + 1) U (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) (fun x : A => E x) := by
  let κ : Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U) → Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U) :=
    fun f => phase n U univ - f
  have hκ : ∀ f, κ (κ f) = f := fun f => sub_sub_cancel _ _
  have hiso : Isometry κ := Isometry.of_dist_eq fun f g => dist_sub_left _ _ _
  obtain ⟨ε, hε, l, hodd, hloc⟩ := exists_label_near hκ hiso hT hT' hTc fun f hf => by
    obtain ⟨E, hE, rfl⟩ := hTph f hf
    exact phase_ne_compl hE hU hU0
  refine ⟨ε, hε, fun q X _ _ τ E hE => ?_⟩
  let e : X → Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U) := fun x => phase n U (E x)
  have hτe : ∀ x, e (τ x) = κ (e x) := fun x =>
    phase_compl hUm (hE.measurable x) (hE.measurable _) hU (hE.odd x)
  have he : Continuous e := continuous_iff_continuousAt.2 fun x => by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hE.continuous x)).congr fun y => ?_
    exact (dist_phase (hE.measurable y) (hE.measurable x) hU).symm
  have hOτ : ∀ x, e x ∈ thickening ε T → e (τ x) ∈ thickening ε T := fun x hx => by
    obtain ⟨f, hf, hxf⟩ := mem_thickening_iff.1 hx
    exact mem_thickening_iff.2 ⟨κ f, hTc f hf, by rw [hτe, hiso.dist_eq]; exact hxf⟩
  have hAτ : ∀ x ∈ {x | e x ∉ thickening ε T}, τ x ∈ {x | e x ∉ thickening ε T} := fun x hx h => by
    have h1 := hOτ _ h
    rw [hE.involutive] at h1
    exact hx h1
  have hO : IsOpen {x | e x ∈ thickening ε T} := isOpen_thickening.preimage he
  have hA : IsClosed {x | e x ∉ thickening ε T} := hO.isClosed_compl
  refine ⟨{x | e x ∉ thickening ε T}, hAτ, hA, fun x hx => hx, hE.restrict subset_rfl hAτ fun hvan => ?_⟩
  refine hE.detects (cupPowerVanishes_of_union hE.continuous_involution hE.involutive hE.free hA hAτ hO
    (fun x hx => hOτ x hx) (fun x => (em (e x ∈ thickening ε T)).symm) (l := fun x => l (e x))
    (fun x hx => ?_) (fun x hx => ?_) hvan)
  · rw [hτe]
    exact hodd _ hx
  · filter_upwards [hO.mem_nhds hx, he.continuousAt.eventually (ball_mem_nhds (e x) hε)] with y hy hyx
    exact hloc _ hy _ hx hyx

/-- **Consecutive widths are different.**  Let `U` have finite positive volume and `ω_p(U) < ∞`, `p ≥ 1`.  Let `T`
be a compact totally disconnected set of phases that contains `1 - f` with `f`.  Suppose that every
`p`-sweepout with all perimeters at most `ω_p(U) + δ`, `δ` small, has a member close to `T`.  Then
`ω_p(U) < ω_{p + 1}(U)`. -/
theorem width_lt_width_succ {U : Set M} (hUm : MeasurableSet U)
    (hU : (μHE[n + 1] : Measure M) U ≠ ⊤) (hU0 : (μHE[n + 1] : Measure M) U ≠ 0)
    {T : Set (Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U))}
    (hT : IsCompact T) (hT' : IsTotallyDisconnected T)
    (hTph : ∀ f ∈ T, ∃ E, MeasurableSet E ∧ f = phase n U E)
    (hTc : ∀ f ∈ T, phase n U univ - f ∈ T) {p : ℕ} (hp : 1 ≤ p) (hfin : width n p U ≠ ⊤)
    (hminmax : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X) (E : X → Set M),
        IsSweepout n p U τ E → (∀ x, perimeter n (E x) U ≤ width n p U + δ) →
        ∃ x, phase n U (E x) ∈ thickening ε T) :
    width n p U < width n (p + 1) U := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨ε, hε, haway⟩ := exists_sweepout_away hUm hU hU0 hT hT' hTph hTc
  obtain ⟨δ, hδ, hclose⟩ := hminmax ε hε
  obtain ⟨c, ⟨X, _, _, τ, E, hE, hc⟩, hcδ⟩ := sInf_lt_iff.1
    (hle.trans_lt (ENNReal.lt_add_right hfin hδ.ne'))
  obtain ⟨A, hAτ, hA, hfar, hEA⟩ := haway q X _ ‹_› τ E hE
  obtain ⟨x, hx⟩ := hclose A inferInstance (isCompact_iff_compactSpace.1 hA.isCompact) _ _ hEA
    fun x => (hc x).trans hcδ.le
  exact hfar x x.2 hx

/-- **Exclusion of the uncut case** in the proof of Proposition 2.9.  Let `n ≥ 1`, and let `U` have finite positive volume.
Suppose that all widths of `U` are positive integer multiples of finitely many positive numbers, the areas of
the walls, that they satisfy the Weyl bound, and that for every `p` almost minimal sweepouts come close to a
compact totally disconnected set of phases that contains `1 - f` with `f`.  This is impossible. -/
theorem uncut_case_impossible {U : Set M} (hn : 1 ≤ n) (hUm : MeasurableSet U)
    (hU : (μHE[n + 1] : Measure M) U ≠ ⊤) (hU0 : (μHE[n + 1] : Measure M) U ≠ 0) {R : ℕ}
    {area : Fin R → ℝ} (harea : ∀ i, 0 < area i)
    (hval : ∀ p, 1 ≤ p → ∃ (i : Fin R) (m : ℕ), 0 < m ∧ width n p U = ENNReal.ofReal (m * area i))
    {C : ℝ} (hweyl : ∀ p : ℕ, 1 ≤ p → width n p U ≤ ENNReal.ofReal (C * (p : ℝ) ^ (1 / ((n : ℝ) + 1))))
    (hminmax : ∀ p, 1 ≤ p → ∃ T : Set (Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U)),
      IsCompact T ∧ IsTotallyDisconnected T ∧ (∀ f ∈ T, ∃ E, MeasurableSet E ∧ f = phase n U E) ∧
      (∀ f ∈ T, phase n U univ - f ∈ T) ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X) (E : X → Set M),
          IsSweepout n p U τ E → (∀ x, perimeter n (E x) U ≤ width n p U + δ) →
          ∃ x, phase n U (E x) ∈ thickening ε T) : False := by
  have hfin : ∀ p, 1 ≤ p → width n p U ≠ ⊤ := fun p hp => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hweyl p hp)
  let w : ℕ → ℝ := fun p => (width n p U).toReal
  have hpos : ∀ p, 1 ≤ p → 0 < w p := fun p hp => by
    change 0 < (width n p U).toReal
    obtain ⟨i, m, hm, h⟩ := hval p hp
    have h1 : 0 < (m : ℝ) * area i := mul_pos (by exact_mod_cast hm) (harea i)
    rw [h, ENNReal.toReal_ofReal h1.le]
    exact h1
  have hCpos : ∀ p : ℕ, 1 ≤ p → 0 ≤ C * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := fun p hp => by
    by_contra hneg
    have h1 := hweyl p hp
    rw [ENNReal.ofReal_of_nonpos (not_le.1 hneg).le, nonpos_iff_eq_zero] at h1
    have h2 : 0 < (width n p U).toReal := hpos p hp
    rw [h1] at h2
    exact lt_irrefl _ h2
  refine not_strictly_increasing_widths hn harea (C := C) (hpos 1 le_rfl)
    (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨T, hT, hT', hTph, hTc, hclose⟩ := hminmax p hp
    exact (ENNReal.toReal_lt_toReal (hfin p hp) (hfin (p + 1) (by omega))).2
      (width_lt_width_succ hUm hU hU0 hT hT' hTph hTc hp (hfin p hp) hclose)
  · obtain ⟨i, m, hm, h⟩ := hval p hp
    exact ⟨i, m, by change (width n p U).toReal = _; rw [h, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg m) (harea i).le)]⟩
  · exact ENNReal.toReal_le_of_le_ofReal (hCpos p hp) (hweyl p hp)

end FreeBoundaryYau
