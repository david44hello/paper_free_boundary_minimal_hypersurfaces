-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import FreeBoundaryYau.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The powers of the class of a double cover

Section 4.2 and the proof of Proposition 5.2.  Let `τ` be a free involution of `X`.  The class `λ` of
the double cover `X → X / τ` lies in `H¹(X / τ; ℤ₂)`, and `p`-sweepouts are the families with `λ ^ p ≠ 0`.
We write this down with Alexander-Spanier cochains: a `k`-cochain of `X / τ` is a function of `k + 1`
points of `X` that does not change if `τ` is applied to all points, and only its values at points
close to each other count.  If `σ` is any function with `σ (τ x) = σ x + 1`, then
`(x, y) ↦ σ x + σ y` is a cocycle of the class `λ`.  For finite complexes this is the usual cohomology.

The main result is the cup product step of the proof of Proposition 5.2: if `λ ^ p` vanishes on a closed
set `A` and the double cover is trivial over an open set `O`, and `A ∪ O` is everything, then
`λ ^ (p + 1) = 0`.
-/

@[expose] public section

open Set Filter Topology

namespace FreeBoundaryYau

variable {X : Type*}

theorem two_eq_zero_zmod : (2 : ZMod 2) = 0 := rfl

theorem cocyclePower_succ (σ : X → ZMod 2) (p : ℕ) (y : Fin (p + 2) → X) :
    cocyclePower σ (p + 1) y = (σ (y 0) + σ (y 1)) * cocyclePower σ p fun k => y k.succ := by
  unfold cocyclePower
  rw [Fin.prod_univ_succ]
  rfl

/-- The coboundary of the product of a coboundary `s x + s y` and a cochain. -/
theorem coboundary_mul {q : ℕ} (s : X → ZMod 2) (F : (Fin (q + 1) → X) → ZMod 2)
    (y : Fin (q + 3) → X) :
    coboundary (fun z : Fin (q + 2) → X => (s (z 0) + s (z 1)) * F fun k => z k.succ) y =
      (s (y 0) + s (y 1)) * coboundary F fun k => y k.succ := by
  unfold coboundary
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := q + 1)]
  have h1 : ∀ j : Fin (q + 1), (j.succ.succ).succAbove (1 : Fin (q + 2)) = 1 := fun j => by
    have : (1 : Fin (q + 2)) = Fin.succ 0 := rfl
    rw [this, Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
    rfl
  have h2 : (Fin.succ (0 : Fin (q + 2))).succAbove (1 : Fin (q + 2)) = (1 : Fin (q + 2)).succ := by
    have : (1 : Fin (q + 2)) = Fin.succ 0 := rfl
    rw [this, Fin.succ_succAbove_succ, Fin.zero_succAbove]
  simp only [Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, h1, h2,
    ← Finset.mul_sum]
  have h3 : (Fin.succ (0 : Fin (q + 2))) = 1 := rfl
  rw [h3]
  linear_combination
    (s (y (Fin.succ 1)) * F fun k => y k.succ.succ) * two_eq_zero_zmod

/-- The powers of the cocycle are cocycles. -/
theorem coboundary_cocyclePower (σ : X → ZMod 2) (p : ℕ) (y : Fin (p + 2) → X) :
    coboundary (cocyclePower σ p) y = 0 := by
  induction p with
  | zero =>
    simp only [coboundary, cocyclePower, Finset.univ_eq_empty, Finset.prod_empty]
    rfl
  | succ p ih =>
    have h : cocyclePower σ (p + 1) =
        fun z : Fin (p + 2) → X => (σ (z 0) + σ (z 1)) * cocyclePower σ p fun k => z k.succ :=
      funext fun z => cocyclePower_succ σ p z
    rw [h, coboundary_mul, ih, mul_zero]

/-- The coboundary of the product of a function and a power of the cocycle. -/
theorem coboundary_mul_cocyclePower (b σ : X → ZMod 2) (p : ℕ) (y : Fin (p + 2) → X) :
    coboundary (fun z : Fin (p + 1) → X => b (z 0) * cocyclePower σ p z) y =
      (b (y 0) + b (y 1)) * cocyclePower σ p fun k => y k.succ := by
  have h := coboundary_cocyclePower σ p y
  unfold coboundary at h ⊢
  rw [Fin.sum_univ_succ] at h ⊢
  simp only [Fin.zero_succAbove, Fin.succ_succAbove_zero, ← Finset.mul_sum] at h ⊢
  have h3 : (Fin.succ (0 : Fin (p + 1))) = 1 := rfl
  rw [h3]
  linear_combination b (y 0) * h - (b (y 0) * cocyclePower σ p fun k => y k.succ) * two_eq_zero_zmod

theorem coboundary_add {p : ℕ} (c d : (Fin p → X) → ZMod 2) (y : Fin (p + 1) → X) :
    coboundary (fun z => c z + d z) y = coboundary c y + coboundary d y :=
  Finset.sum_add_distrib

/-- For a free involution there is a function that tells the two points of each orbit apart. -/
theorem exists_label {τ : X → X} (hτ : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) :
    ∃ s : X → ZMod 2, ∀ x, s (τ x) = s x + 1 := by
  classical
  let r : X → X → Prop := WellOrderingRel
  refine ⟨fun x => if r x (τ x) then 0 else 1, fun x => ?_⟩
  simp only [hτ]
  rcases trichotomous_of r x (τ x) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (asymm_of r h), zero_add]
  · exact absurd h.symm (hfree x)
  · rw [ite_eq_left h, ite_eq_right (asymm_of r h)]
    rfl

/-- If the double cover is trivial, then all powers of its class vanish. -/
theorem cupPowerVanishes_of_label [TopologicalSpace X] {τ : X → X} {l : X → ZMod 2}
    (hl : ∀ x, l (τ x) = l x + 1) (hlc : ∀ x, ∀ᶠ y in 𝓝 x, l y = l x) (p : ℕ) :
    CupPowerVanishes τ (p + 1) := by
  refine ⟨l, fun _ => 0, hl, fun _ => rfl, fun x => ⟨_, hlc x, fun y hy => ?_⟩⟩
  have h0 : l (y 0) = l x := hy 0
  have h1 : l (y 1) = l x := hy 1
  rw [cocyclePower_succ, h0, h1]
  simp only [coboundary, Finset.sum_const_zero]
  linear_combination (-(l x) * cocyclePower l p fun k => y k.succ) * two_eq_zero_zmod

/-- A closed invariant set has an equivariant map from the whole space to it that is close to the
identity near the set.  It need not be continuous. -/
theorem exists_equivariant_near [MetricSpace X] {τ : X → X} (hτc : Continuous τ)
    (hτ : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {A : Set X} (hA : IsCompact A) (hne : A.Nonempty)
    (hAτ : ∀ x ∈ A, τ x ∈ A) :
    ∃ r : X → A, (∀ x, r (τ x) = ⟨τ (r x), hAτ _ (r x).2⟩) ∧
      ∀ a : A, Tendsto r (𝓝 (a : X)) (𝓝 a) := by
  classical
  obtain ⟨s, hs⟩ := exists_label hτ hfree
  have hnear : ∀ x, ∃ y ∈ A, Metric.infDist x A = dist x y := fun x =>
    hA.exists_infDist_eq_dist hne x
  choose r₀ hr₀A hr₀ using hnear
  have hr₀t : ∀ a ∈ A, Tendsto r₀ (𝓝 a) (𝓝 a) := by
    intro a ha
    rw [tendsto_iff_dist_tendsto_zero]
    have hle : ∀ x, dist (r₀ x) a ≤ 2 * dist x a := fun x => by
      have h1 : dist (r₀ x) x ≤ dist x a := by
        rw [dist_comm, ← hr₀ x]; exact Metric.infDist_le_dist_of_mem ha
      linarith [dist_triangle (r₀ x) x a]
    refine squeeze_zero (fun _ => dist_nonneg) hle ?_
    have : Tendsto (fun x => 2 * dist x a) (𝓝 a) (𝓝 (2 * dist a a)) :=
      ((continuous_id.dist continuous_const).tendsto a).const_mul 2
    simpa using this
  have h01 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  refine ⟨fun x => if s x = 0 then ⟨r₀ x, hr₀A x⟩ else ⟨τ (r₀ (τ x)), hAτ _ (hr₀A _)⟩, ?_, ?_⟩
  · intro x
    by_cases hx : s x = 0
    · have h1 : s (τ x) ≠ 0 := by rw [hs, hx]; decide
      simp only [hx, h1, ite_true, ite_false, hτ]
    · have h1 : s (τ x) = 0 := by rw [hs, h01 _ hx]; rfl
      simp only [hx, h1, ite_true, ite_false, hτ]
  · intro a
    rw [tendsto_subtype_rng]
    have h1 := hr₀t a a.2
    have h2 : Tendsto (fun x => τ (r₀ (τ x))) (𝓝 (a : X)) (𝓝 (a : X)) := by
      have h3 : Tendsto (fun x => r₀ (τ x)) (𝓝 (a : X)) (𝓝 (τ a)) :=
        (hr₀t _ (hAτ a a.2)).comp (hτc.tendsto a)
      have h4 := (hτc.tendsto (τ a)).comp h3
      rwa [hτ] at h4
    refine (Tendsto.if' (p := fun x => s x = 0) h1 h2).congr fun x => ?_
    by_cases hx : s x = 0 <;> simp [hx]

/-- **The cup product step.**  Let the compact metric space of parameters be the union of the invariant sets `A` and
`O`, `A` closed and `O` open.  If `λ ^ p` vanishes on `A`, `p ≥ 1`, and the double cover is trivial over `O`,
then `λ ^ (p + 1)` vanishes on the whole space. -/
theorem cupPowerVanishes_of_union [MetricSpace X] [CompactSpace X] {τ : X → X} (hτc : Continuous τ)
    (hτ : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {q : ℕ} {A O : Set X} (hA : IsClosed A)
    (hAτ : ∀ x ∈ A, τ x ∈ A) (hO : IsOpen O) (hOτ : ∀ x ∈ O, τ x ∈ O) (hcover : ∀ x, x ∈ A ∨ x ∈ O)
    {l : X → ZMod 2} (hl : ∀ x ∈ O, l (τ x) = l x + 1) (hlc : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, l y = l x)
    (hvan : CupPowerVanishes (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) (q + 1)) :
    CupPowerVanishes τ (q + 2) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have h : ∀ x, x ∈ O := fun x => (hcover x).resolve_left (notMem_empty x)
    exact cupPowerVanishes_of_label (fun x => hl x (h x)) (fun x => hlc x (h x)) (q + 1)
  obtain ⟨r, hrτ, hr⟩ := exists_equivariant_near hτc hτ hfree hA.isCompact hne hAτ
  obtain ⟨σA, cA, hσA, hcA, hloc⟩ := hvan
  let σ₁ : X → ZMod 2 := fun x => σA (r x)
  let σ₂ : X → ZMod 2 := fun x => if x ∈ O then l x else σ₁ x
  let b : X → ZMod 2 := fun x => σ₁ x + σ₂ x
  let F : (Fin (q + 1) → X) → ZMod 2 := fun z => cA fun i => r (z i)
  have hσ₁ : ∀ x, σ₁ (τ x) = σ₁ x + 1 := fun x => by
    simp only [σ₁, hrτ]
    exact hσA (r x)
  have hσ₂ : ∀ x, σ₂ (τ x) = σ₂ x + 1 := fun x => by
    by_cases hx : x ∈ O
    · simp only [σ₂, hx, hOτ x hx, ite_true, hl x hx]
    · have hx' : τ x ∉ O := fun h => hx (by simpa [hτ] using hOτ _ h)
      simp only [σ₂, hx, hx', ite_false, hσ₁]
  have hb : ∀ x, b (τ x) = b x := fun x => by
    simp only [b, hσ₁, hσ₂]
    linear_combination two_eq_zero_zmod
  have hF : ∀ z, F (fun i => τ (z i)) = F z := fun z => by
    simp only [F, hrτ]
    exact hcA fun i => r (z i)
  have hpow : ∀ (k : ℕ) (z : Fin (k + 1) → X),
      cocyclePower σ₁ k (fun i => τ (z i)) = cocyclePower σ₁ k z := fun k z => by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hσ₁]
    linear_combination two_eq_zero_zmod
  refine ⟨σ₁, fun z => (σ₂ (z 0) + σ₂ (z 1)) * (F fun k => z k.succ) +
    b (z 0) * cocyclePower σ₁ (q + 1) z, hσ₁, ?_, ?_⟩
  · intro z
    simp only [hF fun k => z k.succ, hpow (q + 1) z, hσ₂, hb]
    linear_combination (F fun k => z k.succ) * two_eq_zero_zmod
  · -- the coboundary, before anything is said about the points
    have hcob : ∀ y : Fin (q + 3) → X,
        coboundary (fun z : Fin (q + 2) → X => (σ₂ (z 0) + σ₂ (z 1)) * (F fun k => z k.succ) +
          b (z 0) * cocyclePower σ₁ (q + 1) z) y =
        (σ₂ (y 0) + σ₂ (y 1)) * (coboundary F fun k => y k.succ) +
          (b (y 0) + b (y 1)) * cocyclePower σ₁ (q + 1) fun k => y k.succ := fun y => by
      rw [coboundary_add, coboundary_mul σ₂ F y, coboundary_mul_cocyclePower b σ₁ (q + 1) y]
    intro x
    rcases hcover x with hx | hx
    · obtain ⟨N, hN, hNc⟩ := hloc ⟨x, hx⟩
      refine ⟨r ⁻¹' N, hr ⟨x, hx⟩ hN, fun y hy => ?_⟩
      have h1 : (coboundary F fun k => y k.succ) = cocyclePower σ₁ (q + 1) fun k => y k.succ :=
        hNc (fun k => r (y k.succ)) fun i => hy i.succ
      rw [hcob, h1, cocyclePower_succ σ₁ (q + 1) y]
      simp only [b]
      linear_combination ((σ₂ (y 0) + σ₂ (y 1)) *
        cocyclePower σ₁ (q + 1) fun k => y k.succ) * two_eq_zero_zmod
    · refine ⟨O ∩ {y | l y = l x}, inter_mem (hO.mem_nhds hx) (hlc x hx), fun y hy => ?_⟩
      have h2 : ∀ i, σ₂ (y i) = l x := fun i => by
        simp only [σ₂, (hy i).1, ite_true]
        exact (hy i).2
      rw [hcob, cocyclePower_succ σ₁ (q + 1) y]
      simp only [b, h2]
      linear_combination (l x * (coboundary F fun k => y k.succ) +
        l x * cocyclePower σ₁ (q + 1) fun k => y k.succ) * two_eq_zero_zmod

/-- **The class of a double cover with connected total space is not zero.**  So the condition `detects` of
`IsSweepout` can hold for `p = 1`, for example for the double cover of the circle by itself, which is not
constructed here. -/
theorem not_cupPowerVanishes_one [TopologicalSpace X] [ConnectedSpace X] (τ : X → X) :
    ¬ CupPowerVanishes τ 1 := by
  rintro ⟨σ, c, hσ, hc, hloc⟩
  let f : X → ZMod 2 := fun x => σ x + c fun _ => x
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨N, hN, h⟩ := hloc x
    filter_upwards [hN] with y hy
    have h1 := h ![x, y] fun i => by
      fin_cases i
      exacts [mem_of_mem_nhds hN, hy]
    have h2 : (fun k : Fin 1 => (![x, y] : Fin 2 → X) (Fin.succAbove 0 k)) = fun _ => y := by
      ext k; fin_cases k; rfl
    have h3 : (fun k : Fin 1 => (![x, y] : Fin 2 → X) (Fin.succAbove 1 k)) = fun _ => x := by
      ext k; fin_cases k; rfl
    have h4 : c (fun _ => y) + c (fun _ => x) = σ x + σ y := by
      rw [coboundary, Fin.sum_univ_two, h2, h3] at h1
      simpa [cocyclePower] using h1
    simp only [f]
    linear_combination h4 + (σ y - c fun _ => x) * two_eq_zero_zmod
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h1 : f (τ x) = f x := hf.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have h2 : c (fun _ => τ x) = c fun _ => x := hc fun _ => x
  simp only [f, hσ, h2] at h1
  have h3 : (1 : ZMod 2) = 0 := by linear_combination h1
  exact absurd h3 (by decide)

end FreeBoundaryYau
