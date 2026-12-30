-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Two facts about covering maps

The first one is used for the good core in Section 2, the second one for the lower estimate in
Proposition 5.2.
-/

@[expose] public section

open Set

namespace FreeBoundaryYau

/-- **Injectivity extends across the free face.**  Let `N` be Hausdorff and let `p : N → M` be a local
homeomorphism, for example a covering map of manifolds with boundary, and let the dense set `D'` of `M` be the
interior.  If `p` is injective on the interior points of an open set `U`, then it is injective on `U`. -/
theorem injOn_of_injOn_interior {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] [T2Space N]
    {p : N → M} (hp : IsLocalHomeomorph p) {D' : Set M} (hD' : Dense D') {U : Set N} (hU : IsOpen U)
    (hinj : InjOn p (U ∩ p ⁻¹' D')) : InjOn p U := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
  have hopen : IsOpen (p '' (U ∩ A) ∩ p '' (U ∩ B)) :=
    (hp.isOpenMap _ (hU.inter hA)).inter (hp.isOpenMap _ (hU.inter hB))
  have hmem : p x ∈ p '' (U ∩ A) ∩ p '' (U ∩ B) :=
    ⟨⟨x, ⟨hx, hxA⟩, rfl⟩, ⟨y, ⟨hy, hyB⟩, hxy.symm⟩⟩
  obtain ⟨z, hz, hzD⟩ := mem_closure_iff.mp (hD' (p x)) _ hopen hmem
  rcases hz with ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩
  have haD : p a ∈ D' := by
    rw [hpa]
    exact hzD
  have hbD : p b ∈ D' := by
    rw [hpb]
    exact hzD
  have hab : a = b :=
    hinj ⟨ha.1, haD⟩ ⟨hb.1, hbD⟩ (hpa.trans hpb.symm)
  rw [← hab] at hb
  exact Set.disjoint_left.mp hAB ha.2 hb.2

/-- **A phase that never takes half of the volume selects a sheet.**  Let `p : Y → X` be a double
cover with involution `τ`, and let `f` be a continuous function, the volume of the phase in a fixed
region of volume `V`, with `f (τ y) = V - f y`.  If `f` never equals `V / 2`, then `p` has a
continuous section. -/
theorem exists_continuous_section {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {p : Y → X}
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p) {τ : Y → Y}
    (hτ : ∀ y, p (τ y) = p y) (hfib : ∀ y y', p y = p y' → y' = y ∨ y' = τ y) {f : Y → ℝ}
    (hf : Continuous f) {V : ℝ} (hanti : ∀ y, f (τ y) = V - f y) (hne : ∀ y, f y ≠ V / 2) :
    ∃ s : X → Y, Continuous s ∧ (∀ x, p (s x) = x) ∧ ∀ x, f (s x) < V / 2 := by
  classical
  have hlow : IsOpen {y | f y < V / 2} :=
    isOpen_lt hf continuous_const
  have hex : ∀ x : X, ∃ y : Y, p y = x ∧ f y < V / 2 := by
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    rcases lt_or_gt_of_ne (hne y) with hlt | hgt
    · exact ⟨y, hy, hlt⟩
    · refine ⟨τ y, (hτ y).trans hy, ?_⟩
      rw [hanti y]
      linarith only [hgt]
  let s : X → Y := fun x => Classical.choose (hex x)
  have hs : ∀ x, p (s x) = x ∧ f (s x) < V / 2 :=
    fun x => Classical.choose_spec (hex x)
  refine ⟨s, ?_, fun x => (hs x).1, fun x => (hs x).2⟩
  refine continuous_def.mpr ?_
  intro O hO
  have hpre : s ⁻¹' O = p '' (O ∩ {y | f y < V / 2}) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      exact ⟨s x, ⟨hx, (hs x).2⟩, (hs x).1⟩
    · rintro ⟨y, ⟨hyO, hy⟩, rfl⟩
      change s (p y) ∈ O
      change f y < V / 2 at hy
      rcases hfib y (s (p y)) (hs (p y)).1.symm with heq | heq
      · rw [heq]
        exact hyO
      · have hlt := (hs (p y)).2
        rw [heq, hanti y] at hlt
        linarith only [hy, hlt]
  rw [hpre]
  exact hp.isOpenMap _ (hO.inter hlow)

end FreeBoundaryYau
