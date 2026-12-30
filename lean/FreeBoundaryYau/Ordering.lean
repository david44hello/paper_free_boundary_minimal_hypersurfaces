-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import FreeBoundaryYau.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The ordered minimization scheme of Section 3.2

The comparison arguments that order the initial region, the steps of the one-sided minimization
scheme and the barrier use only that the perimeter is submodular.  They are proved here for every
submodular functional `P` on measurable sets.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FreeBoundaryYau

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

variable {μ} {P : Set X → ℝ≥0∞} {f g : X → ℝ≥0∞} {K U A B : Set X}

private theorem integral_split {S T V : Set X} (he : S = T ∪ V)
    (hT : MeasurableSet T) (hV : MeasurableSet V) (hd : Disjoint T V) :
    (∫⁻ x in S, f x ∂μ) = (∫⁻ x in T, f x ∂μ) + ∫⁻ x in V, f x ∂μ := by
  rw [he]
  apply lintegral_union <;> assumption

private theorem comparison_cancel {a b a' b' d : ℝ≥0∞}
    (ha : a < ⊤) (hb : b < ⊤) (ha' : a ≤ a') (hb' : b ≤ b')
    (h : a' + b' + d ≤ a + b) :
    a' ≤ a ∧ b' ≤ b ∧ d = 0 := by
  have hsum : a' + b' ≤ a + b := by
    calc
      a' + b' = a' + b' + 0 := (add_zero _).symm
      _ ≤ a' + b' + d := add_le_add le_rfl bot_le
      _ ≤ a + b := h
  have hab : a + b ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨ha, hb⟩).ne
  refine ⟨?_, ?_, ?_⟩
  · apply (ENNReal.add_le_add_iff_right hb.ne).mp
    exact (add_le_add le_rfl hb').trans hsum
  · apply (ENNReal.add_le_add_iff_left ha.ne).mp
    exact (add_le_add ha' le_rfl).trans hsum
  · refine le_antisymm (show d ≤ 0 from ?_) bot_le
    apply (ENNReal.add_le_add_iff_left hab).mp
    rw [add_zero]
    exact (add_le_add (add_le_add ha' hb') le_rfl).trans h

private theorem comparison_energy (hP : IsSubmodular P) (hg : Measurable g)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hgf : ∀ᵐ x ∂μ, x ∈ A → g x ≤ f x) :
    energy μ P f (A ∩ B) + energy μ P g (A ∪ B) +
      (∫⁻ x in A \ B, f x - g x ∂μ) ≤
      energy μ P f A + energy μ P g B := by
  have hI : MeasurableSet (A ∩ B) := hA.inter hB
  have hD : MeasurableSet (A \ B) := hA.inter hB.compl
  have hfA : (∫⁻ x in A, f x ∂μ) =
      (∫⁻ x in A ∩ B, f x ∂μ) + ∫⁻ x in A \ B, f x ∂μ := by
    refine integral_split ?_ hI hD ?_
    · ext x
      by_cases hx : x ∈ B <;> simp [hx]
    · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hgU : (∫⁻ x in A ∪ B, g x ∂μ) =
      (∫⁻ x in B, g x ∂μ) + ∫⁻ x in A \ B, g x ∂μ := by
    refine integral_split ?_ hB hD ?_
    · ext x
      by_cases hx : x ∈ B <;> simp [hx]
    · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hdiff : (∫⁻ x in A \ B, g x ∂μ) +
      (∫⁻ x in A \ B, f x - g x ∂μ) ≤ ∫⁻ x in A \ B, f x ∂μ := by
    rw [← lintegral_add_left hg]
    apply lintegral_mono_ae
    refine (ae_restrict_iff' hD).2 ?_
    filter_upwards [hgf] with x hx hxD
    exact (add_tsub_cancel_of_le (hx hxD.1)).le
  unfold energy
  rw [hfA, hgU]
  calc
    _ = (P (A ∩ B) + P (A ∪ B)) +
        (((∫⁻ x in A ∩ B, f x ∂μ) + (∫⁻ x in B, g x ∂μ)) +
          ((∫⁻ x in A \ B, g x ∂μ) + (∫⁻ x in A \ B, f x - g x ∂μ))) := by
            ac_rfl
    _ ≤ (P A + P B) +
        (((∫⁻ x in A ∩ B, f x ∂μ) + (∫⁻ x in B, g x ∂μ)) +
          (∫⁻ x in A \ B, f x ∂μ)) :=
      add_le_add (hP A B hA hB) (add_le_add le_rfl hdiff)
    _ = _ := by ac_rfl

private theorem comparison_minimizers (hP : IsSubmodular P) (hg : Measurable g)
    (hA : IsMinimizer μ P f K U A) (hB : IsMinimizer μ P g K U B)
    (hgf : ∀ᵐ x ∂μ, x ∈ A → g x ≤ f x) :
    IsMinimizer μ P f K U (A ∩ B) ∧ IsMinimizer μ P g K U (A ∪ B) ∧
      (∫⁻ x in A \ B, f x - g x ∂μ) = 0 := by
  have hI : MeasurableSet (A ∩ B) := hA.measurable.inter hB.measurable
  have hU : MeasurableSet (A ∪ B) := hA.measurable.union hB.measurable
  have hKI : K ⊆ A ∩ B := fun _ hx => ⟨hA.lower hx, hB.lower hx⟩
  have hIU : A ∩ B ⊆ U := fun _ hx => hA.upper hx.1
  have hKU : K ⊆ A ∪ B := fun _ hx => Or.inl (hA.lower hx)
  have hUU : A ∪ B ⊆ U := by
    intro x hx
    exact hx.elim (fun h => hA.upper h) (fun h => hB.upper h)
  have ha := hA.le (A ∩ B) hI hKI hIU
  have hb := hB.le (A ∪ B) hU hKU hUU
  have he := comparison_energy hP hg hA.measurable hB.measurable hgf
  obtain ⟨hi, hu, hz⟩ := comparison_cancel hA.finite hB.finite ha hb he
  refine ⟨⟨hI, hKI, hIU, hi.trans_lt hA.finite, ?_⟩,
    ⟨hU, hKU, hUU, hu.trans_lt hB.finite, ?_⟩, hz⟩
  · intro F hm hl hr
    exact hi.trans (hA.le F hm hl hr)
  · intro F hm hl hr
    exact hu.trans (hB.le F hm hl hr)

/-- Comparison: for weights with `g ≤ f` almost everywhere on `A`, the intersection of a minimizer for `f` with one for `g`
minimizes for `f`, and the union minimizes for `g`. -/
theorem IsMinimizer.inter_union (hP : IsSubmodular P) (hf : Measurable f) (hg : Measurable g)
    (hA : IsMinimizer μ P f K U A) (hB : IsMinimizer μ P g K U B)
    (hgf : ∀ᵐ x ∂μ, x ∈ A → g x ≤ f x) :
    IsMinimizer μ P f K U (A ∩ B) ∧ IsMinimizer μ P g K U (A ∪ B) := by
  obtain ⟨hi, hu, _⟩ := comparison_minimizers hP hg hA hB hgf
  exact ⟨hi, hu⟩

/-- A minimizer for the larger weight lies in the maximal minimizer for the smaller weight. -/
theorem IsMinimizer.diff_null (hP : IsSubmodular P) (hf : Measurable f) (hg : Measurable g)
    (hA : IsMinimizer μ P f K U A) (hB : IsMaximalMinimizer μ P g K U B)
    (hgf : ∀ᵐ x ∂μ, x ∈ A → g x ≤ f x) : μ (A \ B) = 0 := by
  have hu := (IsMinimizer.inter_union hP hf hg hA hB.toIsMinimizer hgf).2
  have hz := hB.maximal (A ∪ B) hu
  have hsub : A \ B ⊆ (A ∪ B) \ B := by
    intro x hx
    exact ⟨Or.inl hx.1, hx.2⟩
  exact measure_mono_null hsub hz

/-- For strictly ordered weights no maximality is needed: `(c₀ - c) |A \ B| ≤ 0`. -/
theorem IsMinimizer.diff_null_of_lt (hP : IsSubmodular P) (hf : Measurable f) (hg : Measurable g)
    (hA : IsMinimizer μ P f K U A) (hB : IsMinimizer μ P g K U B)
    (hgf : ∀ᵐ x ∂μ, x ∈ A → g x < f x) : μ (A \ B) = 0 := by
  have hweak : ∀ᵐ x ∂μ, x ∈ A → g x ≤ f x := by
    filter_upwards [hgf] with x hx hxA
    exact (hx hxA).le
  have hz := (comparison_minimizers hP hg hA hB hweak).2.2
  have hD : MeasurableSet (A \ B) := hA.measurable.inter hB.measurable.compl
  have hm : Measurable (fun x => f x - g x) := by
    first
    | exact hf.sub hg
    | exact hf.ennreal_sub hg
  have hae : (fun x => f x - g x) =ᵐ[μ.restrict (A \ B)] 0 :=
    (lintegral_eq_zero_iff hm).mp hz
  have hae' : ∀ᵐ x ∂μ, x ∈ A \ B → f x - g x = 0 :=
    (ae_restrict_iff' hD).mp hae
  have hout : ∀ᵐ x ∂μ, x ∉ A \ B := by
    filter_upwards [hgf, hae'] with x hx hy hxD
    exact (hx hxD.1).not_ge (tsub_eq_zero_iff_le.mp (hy hxD))
  have hnull : μ {x | ¬ (x ∉ A \ B)} = 0 := ae_iff.mp hout
  have hsub : A \ B ⊆ {x | ¬ (x ∉ A \ B)} := by
    intro x hx
    exact fun hn => hn hx
  exact measure_mono_null hsub hnull

end FreeBoundaryYau

namespace FreeBoundaryYau

universe u

variable {X : Type u} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X}
  {P : Set X → ℝ≥0∞} {K U : Set X}

/-- Almost every point of `E` lies in its support. -/
theorem ae_mem_essSupport (E : Set X) : ∀ᵐ x ∂μ, x ∈ E → x ∈ essSupport μ E := by
  obtain ⟨b, hbc, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  let t : Set (Set X) := {s ∈ b | μ (E ∩ s) = 0}
  have htc : t.Countable := hbc.mono (fun _ hs => hs.1)
  letI : Countable ↥t := htc.to_subtype
  have hnull : μ (⋃ s : ↥t, E ∩ (s : Set X)) = 0 := by
    apply measure_iUnion_null
    intro s
    exact s.property.2
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro x hx
  change ¬ (x ∈ E → x ∈ essSupport μ E) at hx
  by_contra hn
  apply hx
  intro hxE r hr
  obtain ⟨s, hsb, hxs, hsub⟩ :=
    hb.mem_nhds_iff.mp (Metric.ball_mem_nhds x hr)
  by_contra hμ
  have hzero : μ (E ∩ Metric.ball x r) = 0 :=
    le_antisymm (le_of_not_gt hμ) bot_le
  have hst : s ∈ t := by
    refine ⟨hsb, measure_mono_null ?_ hzero⟩
    intro y hy
    exact ⟨hy.1, hsub hy.2⟩
  apply hn
  exact mem_iUnion.mpr ⟨⟨s, hst⟩, hxE, hxs⟩

theorem measurable_stepWeight (c h : ℝ) (E : Set X) : Measurable (stepWeight μ c h E) := by
  have hd : Continuous (fun x : X => Metric.infDist x (essSupport μ E)) := by
    apply Metric.continuous_infDist_pt
  have hw : Continuous (fun x : X => c + h⁻¹ * Metric.infDist x (essSupport μ E)) :=
    continuous_const.add (continuous_const.mul hd)
  exact ENNReal.measurable_ofReal.comp hw.measurable

theorem essSupport_mono {A B : Set X} (h : μ (A \ B) = 0) : essSupport μ A ⊆ essSupport μ B := by
  intro x hx r hr
  have hsub : A ∩ Metric.ball x r ⊆ (B ∩ Metric.ball x r) ∪ (A \ B) := by
    intro y hy
    by_cases hyB : y ∈ B
    · exact Or.inl ⟨hyB, hy.2⟩
    · exact Or.inr ⟨hy.1, hyB⟩
  have hle : μ (A ∩ Metric.ball x r) ≤ μ (B ∩ Metric.ball x r) + μ (A \ B) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [h, add_zero] at hle
  exact lt_of_lt_of_le (hx r hr) hle

private theorem stepWeight_le_of_subset {A B : Set X} {c d h k : ℝ}
    (hsub : essSupport μ A ⊆ essSupport μ B) (hne : (essSupport μ A).Nonempty)
    (hcd : c ≤ d) (hk : 0 < k) (hkh : k ≤ h) (x : X) :
    stepWeight μ c h B x ≤ stepWeight μ d k A x := by
  have hd : Metric.infDist x (essSupport μ B) ≤ Metric.infDist x (essSupport μ A) := by
    have hne' : (essSupport μ B).Nonempty := hne.mono hsub
    apply Metric.infDist_le_infDist_of_subset <;> assumption
  have hinv : h⁻¹ ≤ k⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hk hkh
  unfold stepWeight
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add hcd
  exact mul_le_mul hinv hd Metric.infDist_nonneg (inv_pos.mpr hk).le

private theorem scheme_step (hP : IsSubmodular P) {c₀ c h : ℝ}
    (hc : 0 ≤ c) (hcc : c < c₀) (hh : 0 < h) {E : ℕ → Set X}
    (hne : (essSupport μ (E 0)).Nonempty)
    (h0 : IsMinimizer μ P (fun _ => ENNReal.ofReal c₀) K U (E 0))
    (hstep : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c h (E i)) K U (E (i + 1)))
    (i : ℕ) :
    (essSupport μ (E i)).Nonempty ∧ μ (E i \ E (i + 1)) = 0 := by
  induction i with
  | zero =>
    refine ⟨hne, ?_⟩
    refine IsMinimizer.diff_null_of_lt hP measurable_const
      (measurable_stepWeight c h (E 0)) h0 (hstep 0).toIsMinimizer ?_
    filter_upwards [ae_mem_essSupport (μ := μ) (E 0)] with x hx hxE
    rw [stepWeight, Metric.infDist_zero_of_mem (hx hxE), mul_zero, add_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hcc)).2 hcc
  | succ i ih =>
    have hsub := essSupport_mono ih.2
    refine ⟨ih.1.mono hsub, ?_⟩
    refine IsMinimizer.diff_null hP (measurable_stepWeight c h (E i))
      (measurable_stepWeight c h (E (i + 1)))
      (hstep i).toIsMinimizer (hstep (i + 1)) ?_
    exact Eventually.of_forall fun x _ =>
      stepWeight_le_of_subset hsub ih.1 le_rfl hh le_rfl x

/-- **The ordered scheme.**  Let `P` be submodular.  Let `E 0` minimize for the constant `c₀`, let `E (i + 1)` be
the maximal minimizer for the weight `c + h⁻¹ dist(x, [E i])` with `h > 0`, and let `Ehat` be the maximal
minimizer for the constant `c`, `0 ≤ c < c₀`.  Then the sets `E i` increase, and all of them lie in `Ehat`, up
to null sets.  The hypothesis `hne` says that the support of `E 0` is nonempty, so that the distance to it is
meaningful. -/
theorem ordered_scheme (hP : IsSubmodular P) {c₀ c h : ℝ} (hc : 0 ≤ c) (hcc : c < c₀) (hh : 0 < h)
    {E : ℕ → Set X} {Ehat : Set X} (hne : (essSupport μ (E 0)).Nonempty)
    (h0 : IsMinimizer μ P (fun _ => ENNReal.ofReal c₀) K U (E 0))
    (hstep : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c h (E i)) K U (E (i + 1)))
    (hhat : IsMaximalMinimizer μ P (fun _ => ENNReal.ofReal c) K U Ehat) (i : ℕ) :
    μ (E i \ E (i + 1)) = 0 ∧ μ (E i \ Ehat) = 0 := by
  refine ⟨(scheme_step hP hc hcc hh hne h0 hstep i).2, ?_⟩
  cases i with
  | zero =>
    refine IsMinimizer.diff_null hP measurable_const measurable_const h0 hhat ?_
    exact Eventually.of_forall fun _ _ => ENNReal.ofReal_le_ofReal hcc.le
  | succ i =>
    refine IsMinimizer.diff_null hP (measurable_stepWeight c h (E i))
      measurable_const (hstep i).toIsMinimizer hhat ?_
    refine Eventually.of_forall fun x _ => ?_
    unfold stepWeight
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hh).le Metric.infDist_nonneg)

/-- Let `P` be submodular.  The scheme increases in the step size `h` and decreases in the constant `c`: for
two schemes with the same first set, which minimizes for `c₀` and has nonempty support, and with
`0 ≤ c ≤ c' < c₀` and `0 < h' ≤ h`, the set `E' i` for `c'` and `h'` lies in `E i` up to a null set. -/
theorem ordered_scheme_mono (hP : IsSubmodular P) {c₀ c c' h h' : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c')
    (hc' : c' < c₀) (hh' : 0 < h') (hhh' : h' ≤ h) {E E' : ℕ → Set X}
    (hne : (essSupport μ (E 0)).Nonempty) (h0 : E' 0 = E 0)
    (hmin : IsMinimizer μ P (fun _ => ENNReal.ofReal c₀) K U (E 0))
    (hstep : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c h (E i)) K U (E (i + 1)))
    (hstep' : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c' h' (E' i)) K U (E' (i + 1))) (i : ℕ) :
    μ (E' i \ E i) = 0 := by
  have hne' : (essSupport μ (E' 0)).Nonempty := by
    rw [h0]
    exact hne
  have hmin' : IsMinimizer μ P (fun _ => ENNReal.ofReal c₀) K U (E' 0) := by
    rw [h0]
    exact hmin
  induction i with
  | zero =>
    simp [h0]
  | succ i ih =>
    have hsub := essSupport_mono ih
    have hnei := (scheme_step hP (hc.trans hcc') hc' hh' hne' hmin' hstep' i).1
    refine IsMinimizer.diff_null hP (measurable_stepWeight c' h' (E' i))
      (measurable_stepWeight c h (E i))
      (hstep' i).toIsMinimizer (hstep i) ?_
    exact Eventually.of_forall fun x _ =>
      stepWeight_le_of_subset hsub hnei hcc' hh' hhh' x

end FreeBoundaryYau
