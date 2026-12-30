-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.FiberBundle.Basic

/-!
# The covering space of a family of local signs

Local functions with values in a discrete group, defined near each point of a space, whose quotients are constant near every point off
a thin set, define a covering space.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace FreeBoundaryYau

private theorem sign_eventually_eq {G : Type} [TopologicalSpace G] [DiscreteTopology G]
    (b : G) : ∀ᶠ c in 𝓝 b, c = b := by
  exact (isOpen_discrete ({b} : Set G)).mem_nhds (Set.mem_singleton b)

private theorem sign_continuousAt_mul {X : Type*} [TopologicalSpace X]
    {G : Type} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (k : X → G) (z : X × G) (hk : ∀ᶠ y in 𝓝 z.1, k y = k z.1) :
    ContinuousAt (fun w : X × G => w.2 * k w.1) z := by
  have h₁ : ∀ᶠ w : X × G in 𝓝 z, k w.1 = k z.1 :=
    (continuous_fst.tendsto z).eventually hk
  have h₂ : ∀ᶠ w : X × G in 𝓝 z, w.2 = z.2 :=
    (continuous_snd.tendsto z).eventually (sign_eventually_eq z.2)
  change Tendsto (fun w : X × G => w.2 * k w.1) (𝓝 z) (𝓝 (z.2 * k z.1))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₁, h₂] with w hw₁ hw₂
  change z.2 * k z.1 = w.2 * k w.1
  rw [hw₁, hw₂]

private theorem exists_sign_changes {X : Type*} [TopologicalSpace X]
    {G : Type} [CommGroup G]
    {Ω : Set X} (hΩ : ∀ y, (𝓝[Ω] y).NeBot)
    {W : X → Set X} (hW : ∀ x, IsOpen (W x))
    {σ : X → X → G}
    (hσ : ∀ x x' y, y ∈ W x → y ∈ W x' →
      ∃ c : G, ∀ᶠ q in 𝓝[Ω] y, σ x q = c * σ x' q) :
    ∃ g : X → X → X → G,
      (∀ i j y, y ∈ W i → y ∈ W j →
        ∀ᶠ q in 𝓝[Ω] y, σ i q = g i j y * σ j q) ∧
      (∀ i y, y ∈ W i → g i i y = 1) ∧
      (∀ i j k y, y ∈ W i → y ∈ W j → y ∈ W k →
        g i j y * g j k y = g i k y) ∧
      (∀ i j y, y ∈ W i → y ∈ W j →
        ∀ᶠ z in 𝓝 y, g i j z = g i j y) := by
  classical
  have hex : ∀ i j y, ∃ c : G, y ∈ W i → y ∈ W j →
      ∀ᶠ q in 𝓝[Ω] y, σ i q = c * σ j q := by
    intro i j y
    by_cases h : y ∈ W i ∧ y ∈ W j
    · obtain ⟨c, hc⟩ := hσ i j y h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨1, fun hi hj => (h ⟨hi, hj⟩).elim⟩
  let g (i j y : X) : G := (hex i j y).choose
  have hg (i j y : X) (hi : y ∈ W i) (hj : y ∈ W j) :
      ∀ᶠ q in 𝓝[Ω] y, σ i q = g i j y * σ j q :=
    (hex i j y).choose_spec hi hj
  have huniq (i j y : X) (hi : y ∈ W i) (hj : y ∈ W j) (c : G)
      (hc : ∀ᶠ q in 𝓝[Ω] y, σ i q = c * σ j q) :
      g i j y = c := by
    haveI : (𝓝[Ω] y).NeBot := hΩ y
    obtain ⟨q, hq, hq'⟩ := ((hg i j y hi hj).and hc).exists
    exact mul_right_cancel (hq.symm.trans hq')
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro i y hi
    apply huniq i i y hi hi
    exact Eventually.of_forall fun q => (one_mul (σ i q)).symm
  · intro i j k y hi hj hk
    symm
    apply huniq i k y hi hk
    filter_upwards [hg i j y hi hj, hg j k y hj hk] with q hq hq'
    rw [hq, hq', mul_assoc]
  · intro i j y hi hj
    have hnear : {q | q ∈ Ω → σ i q = g i j y * σ j q} ∈ 𝓝 y :=
      eventually_nhdsWithin_iff.mp (hg i j y hi hj)
    obtain ⟨V, hsub, hV, hyV⟩ := mem_nhds_iff.mp hnear
    filter_upwards [(hW i).mem_nhds hi, (hW j).mem_nhds hj,
      hV.mem_nhds hyV] with z hzi hzj hzV
    apply huniq i j z hzi hzj
    apply eventually_nhdsWithin_iff.mpr
    exact mem_of_superset (hV.mem_nhds hzV) hsub

universe u

/-- **The covering space of a family of local signs.**  For each `x` let `σ x` be defined on the open neighborhood `W x`.  Near every point
of `W x ∩ W x'` let `σ x` be a constant multiple of `σ x'` in the dense set `Ω`.  Then there is a covering space `p : N → X` with
coordinates `a x` in the fibers over `W x`, such that the products `a x * σ x` do not depend on `x`. -/
theorem exists_sign_cover {X : Type u} [TopologicalSpace X]
    {G : Type} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {Ω : Set X} (hΩ : ∀ y, (𝓝[Ω] y).NeBot)
    {W : X → Set X} (hW : ∀ x, IsOpen (W x)) (hxW : ∀ x, x ∈ W x)
    {σ : X → X → G}
    (hσ : ∀ x x' y, y ∈ W x → y ∈ W x' →
      ∃ c : G, ∀ᶠ q in 𝓝[Ω] y, σ x q = c * σ x' q) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (p : N → X) (a : X → N → G), IsCoveringMap p ∧
      (∀ x, ∀ u, p u ∈ W x → ∀ᶠ w in 𝓝 u, a x w = a x u) ∧
      (∀ x, ∀ y ∈ W x, ∀ g, ∃! u, p u = y ∧ a x u = g) ∧
      ∀ x x' u, p u ∈ W x → p u ∈ W x' → ∀ᶠ q in 𝓝[Ω] (p u), a x u * σ x q = a x' u * σ x' q := by
  obtain ⟨g, hg, hself, hcomp, hloc⟩ := exists_sign_changes hΩ hW hσ
  let Z : FiberBundleCore X X G := {
    baseSet := W
    isOpen_baseSet := hW
    indexAt := id
    mem_baseSet_at := hxW
    coordChange := fun i j y b => b * g i j y
    coordChange_self := by
      intro i y hy b
      change b * g i i y = b
      rw [hself i y hy, mul_one]
    continuousOn_coordChange := by
      intro i j z hz
      have hmem : z.1 ∈ W i ∩ W j := by
        first | exact hz.1 | exact hz
      exact (sign_continuousAt_mul (g i j) z
        (hloc i j z.1 hmem.1 hmem.2)).continuousWithinAt
    coordChange_comp := by
      intro i j k y hy b
      change b * g i j y * g j k y = b * g i k y
      rw [mul_assoc, hcomp i j k y hy.1.1 hy.1.2 hy.2]
  }
  let p : Z.TotalSpace → X := Z.proj
  let a (x : X) (u : Z.TotalSpace) : G := (Z.localTriv x u).2
  let pt (y : X) (b : G) : Z.TotalSpace := ⟨y, b⟩
  have ha (x y : X) (b : G) : a x (pt y b) = b * g y x y := by
    rfl
  refine ⟨Z.TotalSpace, inferInstance, p, a, ?_, ?_, ?_, ?_⟩
  · exact FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  · intro x u hu
    have hmem : u ∈ (Z.localTriv x).source := hu
    have hc : ContinuousAt (a x) u :=
      ((Z.localTriv x).continuousAt hmem).snd
    exact hc.tendsto.eventually (sign_eventually_eq (a x u))
  · intro x y hy b
    have hcancel : b / g y x y * g y x y = b := div_mul_cancel _ _
    refine ⟨pt y (b / g y x y), ⟨rfl, (ha x y _).trans hcancel⟩, ?_⟩
    rintro ⟨z, c⟩ ⟨hz, hc⟩
    change z = y at hz
    subst z
    have hc' : (show G from c) * g y x y = b := (ha x y c).symm.trans hc
    exact congrArg (pt y) (mul_right_cancel (hc'.trans hcancel.symm))
  · rintro x x' ⟨y, b⟩ hy hy'
    change y ∈ W x at hy
    change y ∈ W x' at hy'
    let c : G := b
    change ∀ᶠ q in 𝓝[Ω] y,
      (c * g y x y) * σ x q = (c * g y x' y) * σ x' q
    filter_upwards [hg y x y (hxW y) hy, hg y x' y (hxW y) hy'] with q hq hq'
    exact (mul_assoc c (g y x y) (σ x q)).trans
      ((congrArg (fun t : G => c * t) (hq.symm.trans hq')).trans
        (mul_assoc c (g y x' y) (σ x' q)).symm)

end FreeBoundaryYau
