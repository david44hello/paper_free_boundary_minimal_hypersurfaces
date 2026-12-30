-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Simultaneous deformations in disjoint sets

The mass estimate for the deformed sweepout in the proof of Lemma 4.3.  An element `a` of the group
stands for a relative boundary, and `mass a` for its mass measure.
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

/-- **The increases of mass add up.**  Let the mass of `Φ₀ - Φ v` be at most `m` for `v ∈ S`, and let `Δ v` be a
change that is supported in `U v` and raises the mass of `Φ v` by at most `d v`.  If the sets `U v` are
disjoint, then the simultaneous change of `Φ₀` by all `Δ v` raises its mass by at most the sum of the
numbers `d v + 2 m`. -/
theorem mass_add_sum_le {A P ι : Type*} [AddCommGroup A] [MeasurableSpace P]
    (mass : A → Measure P) [∀ a, IsFiniteMeasure (mass a)] (h0 : mass 0 = 0)
    (hneg : ∀ a, mass (-a) = mass a) (hadd : ∀ a b, mass (a + b) ≤ mass a + mass b) (S : Finset ι)
    {U : ι → Set P} (hU : ∀ v ∈ S, MeasurableSet (U v))
    (hdisj : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (U v) (U w)) {Φ₀ : A} {Φ Δ : ι → A} {d : ι → ℝ}
    {m : ℝ} (hsupp : ∀ v ∈ S, mass (Δ v) (U v)ᶜ = 0)
    (hclose : ∀ v ∈ S, (mass (Φ₀ - Φ v) univ).toReal ≤ m)
    (hchange : ∀ v ∈ S, (mass (Φ v + Δ v) univ).toReal ≤ (mass (Φ v) univ).toReal + d v) :
    (mass (Φ₀ + ∑ v ∈ S, Δ v) univ).toReal ≤
      (mass Φ₀ univ).toReal + ∑ v ∈ S, (d v + 2 * m) := by
  classical
  have hadd_set (a b : A) (V : Set P) :
      mass (a + b) V ≤ mass a V + mass b V := by
    simpa only [Measure.add_apply] using (hadd a b) V
  have hnull (a b : A) (V : Set P) (hb : mass b V = 0) :
      mass (a + b) V = mass a V := by
    apply le_antisymm
    · simpa only [hb, add_zero] using hadd_set a b V
    · simpa only [add_assoc, add_neg_cancel, add_zero, hneg, hb] using
        hadd_set (a + b) (-b) V
  have htriangle (a b : A) :
      (mass (a + b) univ).toReal ≤
        (mass a univ).toReal + (mass b univ).toReal := by
    have ha := measure_ne_top (mass a) univ
    have hb := measure_ne_top (mass b) univ
    rw [← ENNReal.toReal_add ha hb]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
      (hadd_set a b univ)
  have hsingle (v : ι) (hv : v ∈ S) :
      (mass (Φ₀ + Δ v) univ).toReal ≤
        (mass Φ₀ univ).toReal + (d v + 2 * m) := by
    have h₁ := htriangle (Φ v + Δ v) (Φ₀ - Φ v)
    rw [show Φ v + Δ v + (Φ₀ - Φ v) = Φ₀ + Δ v by abel] at h₁
    have h₂ := htriangle Φ₀ (-(Φ₀ - Φ v))
    rw [show Φ₀ + -(Φ₀ - Φ v) = Φ v by abel, hneg] at h₂
    linarith only [h₁, h₂, hchange v hv, hclose v hv]
  have hpair (a b c : A) (V : Set P) (hV : MeasurableSet V)
      (hb : mass b Vᶜ = 0) (hc : mass c V = 0) :
      (mass (a + b + c) univ).toReal + (mass a univ).toReal =
        (mass (a + b) univ).toReal + (mass (a + c) univ).toReal := by
    have hsplit (x : A) :
        (mass x univ).toReal = (mass x V).toReal + (mass x Vᶜ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top (mass x) V)
        (measure_ne_top (mass x) Vᶜ), measure_add_measure_compl hV]
    rw [hsplit (a + b + c), hsplit a, hsplit (a + b), hsplit (a + c)]
    rw [hnull (a + b) c V hc, add_right_comm a b c,
      hnull (a + c) b Vᶜ hb, hnull a b Vᶜ hb, hnull a c V hc]
    abel
  have hsum_null (T : Finset ι) (V : Set P) :
      (∀ w ∈ T, mass (Δ w) V = 0) → mass (∑ w ∈ T, Δ w) V = 0 := by
    induction T using Finset.induction_on with
    | empty =>
        intro _
        simp [h0]
    | @insert w T hw ih =>
        intro hn
        have ht : mass (∑ z ∈ T, Δ z) V = 0 := by
          apply ih
          intro z hz
          exact hn z (Finset.mem_insert.mpr (Or.inr hz))
        rw [Finset.sum_insert hw, hnull (Δ w) (∑ z ∈ T, Δ z) V ht]
        exact hn w (Finset.mem_insert_self _ _)
  have hmain (T : Finset ι) :
      T ⊆ S →
        (mass (Φ₀ + ∑ v ∈ T, Δ v) univ).toReal ≤
          (mass Φ₀ univ).toReal + ∑ v ∈ T, (d v + 2 * m) := by
    induction T using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert v T hv ih =>
        intro hT
        have hvS : v ∈ S := hT (Finset.mem_insert_self _ _)
        have hTS : T ⊆ S := by
          intro w hw
          exact hT (Finset.mem_insert.mpr (Or.inr hw))
        have hzero : mass (∑ w ∈ T, Δ w) (U v) = 0 := by
          apply hsum_null
          intro w hw
          have hvw : v ≠ w := by
            intro heq
            exact hv (heq.symm ▸ hw)
          have hsub : U v ⊆ (U w)ᶜ := by
            intro p hp hp'
            exact Set.disjoint_left.mp (hdisj v hvS w (hTS hw) hvw) hp hp'
          exact measure_mono_null hsub (hsupp w (hTS hw))
        have heq := hpair Φ₀ (Δ v) (∑ w ∈ T, Δ w) (U v)
          (hU v hvS) (hsupp v hvS) hzero
        have hprev := ih hTS
        have hstep := hsingle v hvS
        rw [Finset.sum_insert hv, Finset.sum_insert hv,
          ← add_assoc Φ₀ (Δ v) (∑ w ∈ T, Δ w)]
        linarith only [heq, hprev, hstep]
  exact hmain S (by intro v hv; exact hv)

end FreeBoundaryYau
