-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The polynomial family on a product end

Upper estimate of Proposition 5.2: on the end `G × [0, T]`, with a height shift `τ` on each piece of `G`, the
sets `{P_v (s + τ) < 0}`, `P_v (s) = ∑ v_j s ^ j`, depend continuously in volume on the coefficients
`v ≠ 0`, and opposite coefficients give complementary sets.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Polynomial

namespace FreeBoundaryYau

variable {Y : Type*} [MeasurableSpace Y]

private theorem finite_zeros {p : ℕ} {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) (t : ℝ) :
    {s : ℝ | ∑ j, v j * (s + t) ^ (j : ℕ) = 0}.Finite := by
  classical
  set P : ℝ[X] := ∑ j : Fin (p + 1), C (v j) * X ^ (j : ℕ) with hPdef
  have hP : P ≠ 0 := by
    intro h
    apply hv
    funext i
    have hc := congrArg (fun Q : ℝ[X] => Q.coeff (i : ℕ)) h
    simp only [hPdef, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hj
      have : (i : ℕ) ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
      simp [this]
    · simp
  have hroots : {x : ℝ | P.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hP
  refine (hroots.preimage (f := fun s : ℝ => s + t) (fun a _ b _ h => by simpa using h)).subset ?_
  intro s hs
  simpa [hPdef, Polynomial.IsRoot, Polynomial.eval_finsetSum] using hs

private theorem measurable_value {p : ℕ} {τ : Y → ℝ} (hτ : Measurable τ) (v : Fin (p + 1) → ℝ) :
    Measurable fun q : Y × ℝ => ∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_snd.add (hτ.comp measurable_fst)).pow_const _).const_mul _

/-- The sets of the family are measurable. -/
theorem measurableSet_polyPhase {p : ℕ} {τ : Y → ℝ} (hτ : Measurable τ) (T : ℝ)
    (v : Fin (p + 1) → ℝ) : MeasurableSet (polyPhase τ T v) :=
  (measurableSet_Icc.preimage measurable_snd).inter
    (measurableSet_lt (measurable_value hτ v) measurable_const)

private theorem null_zeros {p : ℕ} (μ : Measure Y) [SFinite μ] {τ : Y → ℝ} (hτ : Measurable τ)
    {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)), ∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) ≠ 0 := by
  have hm : MeasurableSet {q : Y × ℝ | ∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) = 0} :=
    measurableSet_eq_fun (measurable_value hτ v) measurable_const
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.measure_prod_null hm]
  exact Eventually.of_forall fun y => (finite_zeros hv (τ y)).measure_zero _

/-- **The polynomial family is continuous in volume** (Proposition 5.2, upper estimate).  Let `μ` be a finite
measure on the base `Y`, the area of `G`, and let `τ` be the height shift.  At every coefficient vector `v ≠ 0`
the volume of the symmetric difference of the sets for `w` and `v` tends to zero as `w → v`. -/
theorem tendsto_volume_polyPhase {p : ℕ} (μ : Measure Y) [IsFiniteMeasure μ] {τ : Y → ℝ}
    (hτ : Measurable τ) (T : ℝ) {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    Tendsto (fun w => (μ.prod (volume : Measure ℝ)) (symmDiff (polyPhase τ T w) (polyPhase τ T v)))
      (𝓝 v) (𝓝 0) := by
  classical
  have hmeas : ∀ w : Fin (p + 1) → ℝ, MeasurableSet (symmDiff (polyPhase τ T w) (polyPhase τ T v)) := fun w =>
    (measurableSet_polyPhase hτ T w).symmDiff (measurableSet_polyPhase hτ T v)
  have hbox : MeasurableSet ((univ : Set Y) ×ˢ Icc (0 : ℝ) T) := MeasurableSet.univ.prod measurableSet_Icc
  have hlim : Tendsto (fun w : Fin (p + 1) → ℝ => ∫⁻ q, (symmDiff (polyPhase τ T w) (polyPhase τ T v)).indicator 1 q
      ∂(μ.prod (volume : Measure ℝ))) (𝓝 v) (𝓝 (∫⁻ _, 0 ∂(μ.prod (volume : Measure ℝ)))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (((univ : Set Y) ×ˢ Icc (0 : ℝ) T).indicator 1) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun w => measurable_one.indicator (hmeas w)
    · refine Eventually.of_forall fun w => Eventually.of_forall fun q => ?_
      refine indicator_le_indicator_of_subset ?_ (fun _ => zero_le) q
      rintro x (hx | hx)
      · exact ⟨mem_univ _, hx.1.1⟩
      · exact ⟨mem_univ _, hx.1.1⟩
    · rw [lintegral_indicator_one hbox, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
    · filter_upwards [null_zeros μ hτ hv] with q hq
      have hcont : Tendsto (fun w : Fin (p + 1) → ℝ => ∑ j : Fin (p + 1), w j * (q.2 + τ q.1) ^ (j : ℕ)) (𝓝 v)
          (𝓝 (∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ))) := by
        have hc : Continuous fun w : Fin (p + 1) → ℝ => ∑ j : Fin (p + 1), w j * (q.2 + τ q.1) ^ (j : ℕ) := by fun_prop
        exact hc.tendsto v
      have hsign : ∀ᶠ w : Fin (p + 1) → ℝ in 𝓝 v, (∑ j : Fin (p + 1), w j * (q.2 + τ q.1) ^ (j : ℕ) < 0 ↔
          ∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) < 0) := by
        rcases lt_or_gt_of_ne hq with h | h
        · filter_upwards [hcont.eventually_lt_const h] with w hw
          exact ⟨fun _ => h, fun _ => hw⟩
        · filter_upwards [hcont.eventually_const_lt h] with w hw
          exact ⟨fun h' => absurd h' hw.not_gt, fun h' => absurd h' h.not_gt⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsign] with w hw
      have : q ∉ symmDiff (polyPhase τ T w) (polyPhase τ T v) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h2 ⟨h1.1, hw.1 h1.2⟩
        · exact h2 ⟨h1.1, hw.2 h1.2⟩
      simp [indicator_of_notMem this]
  simpa [lintegral_indicator_one (hmeas _)] using hlim

/-- **Opposite coefficients give complementary sets**: for `v ≠ 0` the sets for `v` and `-v` are complementary in
the end `Y × [0, T]`, up to a null set. -/
theorem polyPhase_neg_ae_eq {p : ℕ} (μ : Measure Y) [SFinite μ] {τ : Y → ℝ} (hτ : Measurable τ) (T : ℝ)
    {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    polyPhase τ T (-v) =ᵐ[μ.prod (volume : Measure ℝ)] ((univ ×ˢ Icc 0 T) \ polyPhase τ T v : Set (Y × ℝ)) := by
  filter_upwards [null_zeros μ hτ hv] with q hq
  have hneg : ∑ j, (-v) j * (q.2 + τ q.1) ^ (j : ℕ) = -∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) := by
    simp [Finset.sum_neg_distrib]
  change (q.2 ∈ Icc 0 T ∧ ∑ j, (-v) j * (q.2 + τ q.1) ^ (j : ℕ) < 0) ↔
    ((q.1 ∈ univ ∧ q.2 ∈ Icc 0 T) ∧ ¬(q.2 ∈ Icc 0 T ∧ ∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) < 0))
  rw [hneg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨mem_univ _, h1⟩, fun h => by linarith [h.2]⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : ¬∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) < 0 := fun h => h2 ⟨h1, h⟩
    have h4 := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hq)
    linarith

end FreeBoundaryYau
