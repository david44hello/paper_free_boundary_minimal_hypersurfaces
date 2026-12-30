-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Two steps in the proof of Lemma 4.4

A function with a local minimum at every point is constant on some open set (Step 3), and a strictly
concave deformation can be run in one of the two directions with a uniform loss of mass (Step 4).
-/

@[expose] public section

open Set Topology

namespace FreeBoundaryYau

/-- A real function with a local minimum at every point of a second countable space has a countable
range. -/
theorem countable_range_of_isLocalMin {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {f : X → ℝ} (h : ∀ x, IsLocalMin f x) : (range f).Countable := by
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis X
  refine (hBc.image (fun U => sInf (f '' U))).mono ?_
  rintro _ ⟨x, rfl⟩
  have hx : {z | f x ≤ f z} ∈ 𝓝 x := h x
  obtain ⟨U, hU, hxU, hle⟩ := hB.mem_nhds_iff.mp hx
  refine ⟨U, hU, ?_⟩
  have hl : IsLeast (f '' U) (f x) := by
    refine ⟨⟨x, hxU, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hle hz
  exact hl.csInf_eq

/-- **Step 3 of Lemma 4.4.**  A continuous function with a local minimum at every point of a nonempty
locally compact second countable Hausdorff space is constant on a nonempty open set. -/
theorem exists_isOpen_eq_const {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [LocallyCompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, IsLocalMin f x) :
    ∃ (s : ℝ) (W : Set X), IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, f x = s := by
  letI : Countable (range f) := (countable_range_of_isLocalMin h).to_subtype
  let F : range f → Set X := fun s => f ⁻¹' {s.val}
  have hclosed : ∀ s, IsClosed (F s) := by
    intro s
    exact isClosed_singleton.preimage hf
  have hcover : (⋃ s : range f, F s) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⟨f x, ⟨x, rfl⟩⟩, rfl⟩
  have hint : ∃ s : range f, (interior (F s)).Nonempty := by
    apply nonempty_interior_of_iUnion_of_closed
    all_goals first | exact hclosed | exact hcover | exact hcover.ge
  obtain ⟨s, hs⟩ := hint
  refine ⟨s.val, interior (F s), isOpen_interior, hs, ?_⟩
  intro x hx
  have hx' : x ∈ F s := interior_subset hx
  exact hx'

private theorem antitoneOn_Icc_of_nonpos {F D : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt F (D x) (Icc a b) x)
    (hd : ∀ x ∈ Icc a b, D x ≤ 0) :
    AntitoneOn F (Icc a b) := by
  have hder : ∀ x ∈ interior (Icc a b), HasDerivAt F (D x) x := by
    intro x hx
    exact (h x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun x hx => (h x hx).continuousWithinAt
  · exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hder x hx).deriv]
    exact hd x (interior_subset hx)

/-- **Step 4 of Lemma 4.4.**  Let `T, c > 0`, and let `f` be twice differentiable on `[-T, T]` with `f 0 = 0` and
`f'' ≤ -c`.  Then in one of the two directions `f` is strictly decreasing and falls to at most `-c T² / 2`. -/
theorem exists_sign_drop {f f' f'' : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (h0 : f 0 = 0)
    (hf : ∀ s ∈ Icc (-T) T, HasDerivWithinAt f (f' s) (Icc (-T) T) s)
    (hf' : ∀ s ∈ Icc (-T) T, HasDerivWithinAt f' (f'' s) (Icc (-T) T) s)
    (hneg : ∀ s ∈ Icc (-T) T, f'' s ≤ -c) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictAntiOn (fun s => f (σ * s)) (Icc 0 T) ∧
      f (σ * T) ≤ -(c * T ^ 2 / 2) := by
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have hid (x : ℝ) :
      HasDerivWithinAt (fun t : ℝ => t) 1 (Icc (-T) T) x :=
    (hasDerivAt_id x).hasDerivWithinAt
  have hlin : AntitoneOn (fun x => f' x + c * x) (Icc (-T) T) := by
    refine antitoneOn_Icc_of_nonpos (D := fun x => f'' x + c * 1) ?_ ?_
    · intro x hx
      exact (hf' x hx).add ((hid x).const_mul c)
    · intro x hx
      change f'' x + c * 1 ≤ 0
      linarith [hneg x hx]
  let q : ℝ → ℝ := fun x => f x + c / 2 * (x * x)
  have dq (x : ℝ) (hx : x ∈ Icc (-T) T) :
      HasDerivWithinAt q (f' x + c * x) (Icc (-T) T) x := by
    have hsq :
        HasDerivWithinAt (fun t : ℝ => t * t) (x + x) (Icc (-T) T) x := by
      have hprod := (hid x).mul (hid x)
      simp only [one_mul, mul_one] at hprod
      exact hprod
    rw [show f' x + c * x = f' x + c / 2 * (x + x) by ring]
    exact (hf x hx).add (hsq.const_mul (c / 2))
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      AntitoneOn (fun s => q (σ * s)) (Icc 0 T) := by
    by_cases hp : f' 0 ≤ 0
    · have hsub : Icc (0 : ℝ) T ⊆ Icc (-T) T := by
        intro x hx
        exact ⟨hm.1.trans hx.1, hx.2⟩
      have hright : AntitoneOn q (Icc 0 T) := by
        refine antitoneOn_Icc_of_nonpos (D := fun x => f' x + c * x) ?_ ?_
        · intro x hx
          exact (dq x (hsub hx)).mono hsub
        · intro x hx
          have hle : f' x + c * x ≤ f' 0 + c * 0 :=
            hlin hm (hsub hx) hx.1
          exact hle.trans (by simpa using hp)
      refine ⟨1, Or.inl rfl, ?_⟩
      simpa only [one_mul] using hright
    · have hsub : Icc (-T) (0 : ℝ) ⊆ Icc (-T) T := by
        intro x hx
        exact ⟨hx.1, hx.2.trans hT.le⟩
      have hleft : AntitoneOn (fun x => -q x) (Icc (-T) 0) := by
        refine antitoneOn_Icc_of_nonpos (D := fun x => -(f' x + c * x)) ?_ ?_
        · intro x hx
          exact ((dq x (hsub hx)).mono hsub).neg
        · intro x hx
          apply neg_nonpos.mpr
          have hle : f' 0 + c * 0 ≤ f' x + c * x :=
            hlin (hsub hx) hm hx.2
          exact le_trans (by simpa using (lt_of_not_ge hp).le) hle
      have hmem : ∀ x ∈ Icc (0 : ℝ) T, -x ∈ Icc (-T) 0 := by
        intro x hx
        exact ⟨neg_le_neg hx.2, neg_nonpos.mpr hx.1⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro x hx y hy hxy
      simp only [neg_one_mul]
      exact neg_le_neg_iff.mp (hleft (hmem y hy) (hmem x hx) (neg_le_neg hxy))
  obtain ⟨σ, hσ, hq⟩ := hsign
  have hcomp (x : ℝ) : q (σ * x) = f (σ * x) + c / 2 * (x * x) := by
    rcases hσ with e | e <;> simp [q, e]
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro x hx y hy hxy
    have hle : q (σ * y) ≤ q (σ * x) := hq hx hy hxy.le
    rw [hcomp y, hcomp x] at hle
    have hsq : x * x < y * y := mul_self_lt_mul_self hx.1 hxy
    have hstrict : c / 2 * (x * x) < c / 2 * (y * y) :=
      mul_lt_mul_of_pos_left hsq (half_pos hc)
    refine lt_of_not_ge fun hge => ?_
    exact (not_lt_of_ge hle) (add_lt_add_of_le_of_lt hge hstrict)
  · have hle : q (σ * T) ≤ q (σ * 0) :=
      hq ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    have hq0 : q 0 = 0 := by simp [q, h0]
    rw [hcomp T, mul_zero, hq0] at hle
    rw [show c * T ^ 2 / 2 = c / 2 * (T * T) by ring]
    linarith only [hle]

end FreeBoundaryYau
