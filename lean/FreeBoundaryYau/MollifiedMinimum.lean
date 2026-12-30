-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The mollified minimum

The function that rounds the corners of the approximating walls in Section 4.1.  The mollifier is a
centered probability measure `κ` with support in the cube of radius `ε`.
-/

@[expose] public section

open Set MeasureTheory

namespace FreeBoundaryYau

variable {m : ℕ}

private lemma le_coordMin_iff {a : ℝ} {z : Fin (m + 1) → ℝ} :
    a ≤ coordMin z ↔ ∀ i, a ≤ z i := by
  simp [coordMin, Finset.le_inf'_iff]

private lemma coordMin_le_coord (z : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    coordMin z ≤ z i :=
  le_coordMin_iff.mp (le_refl (coordMin z)) i

private lemma coordMin_mono {z z' : Fin (m + 1) → ℝ} (h : ∀ i, z i ≤ z' i) :
    coordMin z ≤ coordMin z' := by
  exact le_coordMin_iff.mpr fun i => (coordMin_le_coord z i).trans (h i)

private lemma coordMin_add_const (z : Fin (m + 1) → ℝ) (t : ℝ) :
    coordMin (fun i => z i + t) = coordMin z + t := by
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    apply le_coordMin_iff.mpr
    intro i
    exact sub_le_iff_le_add.mpr (coordMin_le_coord (fun k => z k + t) i)
  · apply le_coordMin_iff.mpr
    intro i
    exact add_le_add (coordMin_le_coord z i) le_rfl

private lemma coordMin_sub_lower (z y : Fin (m + 1) → ℝ) {ε : ℝ}
    (hy : ∀ i, |y i| ≤ ε) :
    coordMin z - ε ≤ coordMin (fun i => z i - y i) := by
  apply le_coordMin_iff.mpr
  intro i
  exact sub_le_sub (coordMin_le_coord z i) (abs_le.mp (hy i)).2

private lemma coordMin_sub_upper (z y : Fin (m + 1) → ℝ) {ε : ℝ}
    (hy : ∀ i, |y i| ≤ ε) :
    coordMin (fun i => z i - y i) ≤ coordMin z + ε := by
  apply sub_le_iff_le_add.mp
  apply le_coordMin_iff.mpr
  intro i
  have hi : coordMin (fun k => z k - y k) ≤ z i - y i :=
    coordMin_le_coord (fun k => z k - y k) i
  linarith only [hi, (abs_le.mp (hy i)).1]

private lemma measurable_coordMin_sub (z : Fin (m + 1) → ℝ) :
    Measurable (fun y : Fin (m + 1) → ℝ => coordMin (fun i => z i - y i)) := by
  apply measurable_of_Iio
  intro a
  have heq :
      (fun y : Fin (m + 1) → ℝ => coordMin (fun i => z i - y i)) ⁻¹' Iio a =
        ⋃ i : Fin (m + 1), {y : Fin (m + 1) → ℝ | z i - y i < a} := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq, ← not_le,
      le_coordMin_iff, not_forall]
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  have hi : Measurable (fun y : Fin (m + 1) → ℝ => z i - y i) :=
    measurable_const.sub (measurable_pi_apply i)
  exact measurableSet_lt hi measurable_const

private lemma integrable_coord (κ : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure κ] {ε : ℝ} (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε)
    (i : Fin (m + 1)) :
    Integrable (fun y => y i) κ := by
  refine (integrable_const (μ := κ) ε).mono'
    (measurable_pi_apply i).aestronglyMeasurable ?_
  refine hε.mono ?_
  intro y hy
  change ‖y i‖ ≤ ε
  rw [Real.norm_eq_abs]
  exact hy i

private lemma integrable_coordMin_sub (κ : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure κ] {ε : ℝ} (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε)
    (z : Fin (m + 1) → ℝ) :
    Integrable (fun y => coordMin (fun i => z i - y i)) κ := by
  refine (integrable_const (μ := κ) (|coordMin z| + ε)).mono'
    (measurable_coordMin_sub z).aestronglyMeasurable ?_
  refine hε.mono ?_
  intro y hy
  change ‖coordMin (fun i => z i - y i)‖ ≤ |coordMin z| + ε
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [coordMin_sub_lower z y hy, neg_le_abs (coordMin z)]
  · linarith only [coordMin_sub_upper z y hy, le_abs_self (coordMin z)]

private lemma integral_const_prob (κ : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure κ] (a : ℝ) :
    (∫ _y, a ∂κ) = a := by
  simp [integral_const, Measure.real]

private lemma integral_sub_coord (κ : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure κ] {ε : ℝ} (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε)
    (hcent : ∀ i, ∫ y, y i ∂κ = 0) (a : ℝ) (i : Fin (m + 1)) :
    (∫ y, a - y i ∂κ) = a := by
  rw [integral_sub (integrable_const a) (integrable_coord κ hε i),
    hcent i, sub_zero, integral_const_prob κ a]

private lemma sub_le_sub_of_gap {a b u v ε : ℝ}
    (h : a + 2 * ε ≤ b) (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    a - u ≤ b - v := by
  linarith only [h, (abs_le.mp hu).1, (abs_le.mp hv).2]

private lemma coordMin_sub_le_of_gap (z z' y : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {ε : ℝ} (hy : ∀ i, |y i| ≤ ε)
    (h : ∀ i, z i ≠ z' i → z j + 2 * ε ≤ z' i) :
    coordMin (fun i => z i - y i) ≤ coordMin (fun i => z' i - y i) := by
  apply le_coordMin_iff.mpr
  intro i
  by_cases hi : z i = z' i
  · rw [← hi]
    exact coordMin_le_coord (fun k => z k - y k) i
  · exact (coordMin_le_coord (fun k => z k - y k) j).trans
      (sub_le_sub_of_gap (h i hi) (hy j) (hy i))

/-- The mollified minimum lies between `min z - ε` and `min z`. -/
theorem mollMin_mem_Icc (κ : Measure (Fin (m + 1) → ℝ)) [IsProbabilityMeasure κ] {ε : ℝ}
    (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε) (hcent : ∀ i, ∫ y, y i ∂κ = 0) (z : Fin (m + 1) → ℝ) :
    coordMin z - ε ≤ mollMin κ z ∧ mollMin κ z ≤ coordMin z := by
  have hint := integrable_coordMin_sub κ hε z
  unfold mollMin
  constructor
  · calc
      coordMin z - ε = ∫ _y, coordMin z - ε ∂κ :=
        (integral_const_prob κ (coordMin z - ε)).symm
      _ ≤ ∫ y, coordMin (fun i => z i - y i) ∂κ := by
        refine integral_mono_ae (integrable_const _) hint ?_
        exact hε.mono fun y hy => coordMin_sub_lower z y hy
  · apply le_coordMin_iff.mpr
    intro i
    calc
      (∫ y, coordMin (fun k => z k - y k) ∂κ) ≤ ∫ y, z i - y i ∂κ := by
        refine integral_mono hint
          ((integrable_const (z i)).sub (integrable_coord κ hε i)) ?_
        intro y
        exact coordMin_le_coord (fun k => z k - y k) i
      _ = z i := integral_sub_coord κ hε hcent (z i) i

/-- Where one coordinate is smaller than all others by `2 ε`, nothing is changed. -/
theorem mollMin_eq_of_add_le (κ : Measure (Fin (m + 1) → ℝ)) [IsProbabilityMeasure κ] {ε : ℝ}
    (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε) (hcent : ∀ i, ∫ y, y i ∂κ = 0) {z : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (hj : ∀ i, i ≠ j → z j + 2 * ε ≤ z i) : mollMin κ z = z j := by
  unfold mollMin
  calc
    (∫ y, coordMin (fun i => z i - y i) ∂κ) = ∫ y, z j - y j ∂κ := by
      refine integral_congr_ae (hε.mono ?_)
      intro y hy
      apply le_antisymm
      · exact coordMin_le_coord (fun i => z i - y i) j
      · apply le_coordMin_iff.mpr
        intro i
        by_cases hi : i = j
        · subst i
          exact le_rfl
        · exact sub_le_sub_of_gap (hj i hi) (hy j) (hy i)
    _ = z j := integral_sub_coord κ hε hcent (z j) j

/-- Let `κ` be a probability measure under which all coordinates are at most `ε` in absolute value.  The mollified
minimum is monotone, it commutes with the addition of constants, and it does not depend on coordinates that
exceed another one by `2 ε`. -/
theorem mollMin_properties (κ : Measure (Fin (m + 1) → ℝ)) [IsProbabilityMeasure κ] {ε : ℝ}
    (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε) :
    Monotone (mollMin κ) ∧ (∀ z (t : ℝ), mollMin κ (fun i => z i + t) = mollMin κ z + t) ∧
      ∀ z z' : Fin (m + 1) → ℝ, ∀ j, z j = z' j →
        (∀ i, z i ≠ z' i → z j + 2 * ε ≤ z i ∧ z j + 2 * ε ≤ z' i) →
        mollMin κ z = mollMin κ z' := by
  refine ⟨?_, ?_, ?_⟩
  · intro z z' hzz'
    unfold mollMin
    refine integral_mono (integrable_coordMin_sub κ hε z)
      (integrable_coordMin_sub κ hε z') ?_
    intro y
    apply coordMin_mono
    intro i
    exact sub_le_sub (hzz' i) le_rfl
  · intro z t
    have heq :
        (fun y : Fin (m + 1) → ℝ => coordMin (fun i => z i + t - y i)) =
          (fun y : Fin (m + 1) → ℝ => coordMin (fun i => z i - y i) + t) := by
      funext y
      rw [← coordMin_add_const]
      congr 1
      funext i
      exact add_sub_right_comm (z i) t (y i)
    unfold mollMin
    rw [heq, integral_add (integrable_coordMin_sub κ hε z) (integrable_const t),
      integral_const_prob κ t]
  · intro z z' j hj hgap
    unfold mollMin
    refine integral_congr_ae (hε.mono ?_)
    intro y hy
    apply le_antisymm
    · exact coordMin_sub_le_of_gap z z' y j hy fun i hi => (hgap i hi).2
    · apply coordMin_sub_le_of_gap z' z y j hy
      intro i hi
      rw [← hj]
      exact (hgap i (Ne.symm hi)).1

/-- **The gradient of the mollified minimum**, where it exists, is a convex combination of the unit vectors of
the active coordinates: its entries are nonnegative, their sum is one, and the entry of a coordinate that
exceeds another one by more than `2 ε` is zero.  Here `κ` is a probability measure under which all coordinates
are at most `ε` in absolute value. -/
theorem mollMin_gradient (κ : Measure (Fin (m + 1) → ℝ)) [IsProbabilityMeasure κ] {ε : ℝ}
    (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε) {z : Fin (m + 1) → ℝ} {L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt (mollMin κ) L z) :
    (∀ i, 0 ≤ L (Pi.single i 1)) ∧ ∑ i, L (Pi.single i 1) = 1 ∧
      ∀ i j, z j + 2 * ε < z i → L (Pi.single i 1) = 0 := by
  obtain ⟨hmono, hadd, hloc⟩ := mollMin_properties κ hε
  have hline : ∀ v : Fin (m + 1) → ℝ, HasDerivAt (fun t : ℝ => mollMin κ (z + t • v)) (L v) 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h2 : HasFDerivAt (mollMin κ) L (z + (0 : ℝ) • v) := by simpa using hL
    exact h2.comp_hasDerivAt 0 h1
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · have hm : Monotone fun t : ℝ => mollMin κ (z + t • Pi.single i 1) := fun s t hst => hmono fun k => by
      have h1 : (0 : ℝ) ≤ (Pi.single i 1 : Fin (m + 1) → ℝ) k := by
        by_cases h : k = i
        · subst h; simp
        · simp [h]
      simpa using mul_le_mul_of_nonneg_right hst h1
    have h2 := (hline (Pi.single i 1)).deriv
    rw [← h2]
    exact hm.deriv_nonneg
  · have h1 : ∑ i, L (Pi.single i 1) = L fun _ => 1 := by
      rw [← map_sum]
      congr 1
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : HasDerivAt (fun t : ℝ => mollMin κ (z + t • fun _ => (1 : ℝ))) 1 0 := by
      have h3 : (fun t : ℝ => mollMin κ (z + t • fun _ => (1 : ℝ))) = fun t => mollMin κ z + t := by
        funext t
        rw [← hadd z t]
        congr 1
        ext k
        simp
      rw [h3]
      exact (hasDerivAt_id (0 : ℝ)).const_add _
    rw [h1]
    exact (hline _).unique h2
  · have hne : j ≠ i := by
      rintro rfl
      have h1 : ∀ᵐ _y ∂κ, 0 ≤ ε := hε.mono fun y hy => (abs_nonneg _).trans (hy j)
      obtain ⟨_, h2⟩ := h1.exists
      linarith
    have h1 : (fun t : ℝ => mollMin κ (z + t • Pi.single i 1)) =ᶠ[nhds 0] fun _ => mollMin κ z := by
      have h2 : ∀ᶠ t : ℝ in nhds 0, z j + 2 * ε < z i + t := by
        have h3 : Filter.Tendsto (fun t : ℝ => z i + t) (nhds 0) (nhds (z i + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at h3
        exact h3.eventually (lt_mem_nhds hij)
      filter_upwards [h2] with t ht
      refine hloc _ _ j (by simp [hne]) fun k hk => ?_
      have hki : k = i := by
        by_contra h
        exact hk (by simp [h])
      subst hki
      have h4 : (z + t • (Pi.single k 1 : Fin (m + 1) → ℝ)) j = z j := by simp [hne]
      have h5 : (z + t • (Pi.single k 1 : Fin (m + 1) → ℝ)) k = z k + t := by simp
      rw [h4, h5]
      exact ⟨ht.le, hij.le⟩
    exact (hline _).unique ((hasDerivAt_const (0 : ℝ) (mollMin κ z)).congr_of_eventuallyEq h1)

end FreeBoundaryYau
