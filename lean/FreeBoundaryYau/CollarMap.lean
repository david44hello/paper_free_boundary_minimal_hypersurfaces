-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Moving one graph to another inside a collar

The map `Ψ` in the proof of Lemma 4.2, in the coordinates of the collar: `x` is a point of the
regular portion and `a` the height.
-/

@[expose] public section

open Set

namespace FreeBoundaryYau

private theorem collar_estimate {φ : ℝ → ℝ} {η w d s t u v : ℝ}
    (a b : ℝ) (hw : 0 < w) (hw2 : w * w = η) (hw10 : w ≤ 1 / 10)
    (hd : 0 ≤ d) (hst : |s - t| ≤ η * d) (ht : |t| ≤ η / 2)
    (huv : |u - v| ≤ η / 2 * d)
    (hφ : ∀ r, φ r ∈ Icc 0 1)
    (hφL : ∀ r z, |φ r - φ z| ≤ 2 * |r - z|) :
    |s * φ ((a - u) / w) - t * φ ((b - v) / w)| ≤
      5 * w * (d + |a - b|) := by
  let A := (a - u) / w
  let B := (b - v) / w
  have hsmall : η ≤ w := by
    calc
      η = w * w := hw2.symm
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left (by linarith only [hw10]) hw.le
      _ = w := mul_one w
  have hηd : η / 2 * d ≤ d := by
    calc
      η / 2 * d ≤ 1 * d :=
        mul_le_mul_of_nonneg_right (by linarith only [hsmall, hw10]) hd
      _ = d := one_mul d
  have hA : |φ A| ≤ 1 := by
    rw [abs_of_nonneg (hφ A).1]
    exact (hφ A).2
  have hAB : |A - B| ≤ (|a - b| + η / 2 * d) / w := by
    dsimp [A, B]
    rw [← sub_div, abs_div, abs_of_pos hw]
    apply div_le_div_of_nonneg_right _ hw.le
    rw [show a - u - (b - v) = (a - b) + -(u - v) by ring]
    calc
      |(a - b) + -(u - v)| ≤ |a - b| + |-(u - v)| := abs_add_le _ _
      _ ≤ |a - b| + η / 2 * d := by
        rw [abs_neg]
        exact add_le_add le_rfl huv
  have hcut : |φ A - φ B| ≤ 2 * ((|a - b| + η / 2 * d) / w) :=
    (hφL A B).trans (mul_le_mul_of_nonneg_left hAB (by linarith))
  have hcancel (r : ℝ) : η / 2 * (2 * (r / w)) = w * r := by
    rw [← hw2]
    calc
      w * w / 2 * (2 * (r / w)) = w * (r / w * w) := by ring
      _ = w * r := by rw [div_mul_cancel₀ _ hw.ne']
  change |s * φ A - t * φ B| ≤ _
  calc
    |s * φ A - t * φ B| =
        |(s - t) * φ A + t * (φ A - φ B)| := by
          rw [show s * φ A - t * φ B =
            (s - t) * φ A + t * (φ A - φ B) by ring]
    _ ≤ |(s - t) * φ A| + |t * (φ A - φ B)| := abs_add_le _ _
    _ = |s - t| * |φ A| + |t| * |φ A - φ B| := by
      rw [abs_mul, abs_mul]
    _ ≤ η * d * 1 + η / 2 * (2 * ((|a - b| + η / 2 * d) / w)) :=
      add_le_add
        (mul_le_mul hst hA (abs_nonneg _) ((abs_nonneg _).trans hst))
        (mul_le_mul ht hcut (abs_nonneg _) ((abs_nonneg _).trans ht))
    _ = η * d + w * (|a - b| + η / 2 * d) := by
      rw [mul_one, hcancel]
    _ ≤ w * d + w * (|a - b| + d) :=
      add_le_add (mul_le_mul_of_nonneg_right hsmall hd)
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hηd) hw.le)
    _ ≤ 5 * w * (d + |a - b|) := by
      nlinarith only [mul_nonneg hw.le hd, mul_nonneg hw.le (abs_nonneg (a - b))]

private theorem collar_fiber {f : ℝ → ℝ} {u v w : ℝ}
    (hw : 0 < w) (hgraph : f u = v)
    (hfix : ∀ a, u + w ≤ a → f a = a)
    (h : ∀ a b, |(f a - f b) - (a - b)| ≤ 1 / 2 * |a - b|) :
    StrictMono f ∧ ∀ b, v ≤ b → ∃ a, u ≤ a ∧ f a = b := by
  have hmono : StrictMono f := by
    intro a b hab
    have hl := (abs_le.mp (h b a)).1
    rw [abs_of_pos (sub_pos.mpr hab)] at hl
    linarith
  have hdist (a b ε : ℝ) (hε : 0 < ε) (hab : dist a b < ε / 2) :
      dist (f a) (f b) < ε := by
    rw [Real.dist_eq] at hab ⊢
    obtain ⟨hl, hu⟩ := abs_le.mp (h a b)
    obtain ⟨hl', hu'⟩ := abs_lt.mp hab
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc : Continuous f := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / 2, by linarith, ?_⟩
    intro b hb
    exact hdist _ _ ε hε hb
  refine ⟨hmono, ?_⟩
  intro b hb
  let z := max (u + w) b
  have huz : u + w ≤ z := le_max_left _ _
  have hbz : b ≤ z := le_max_right _ _
  have huz' : u ≤ z := by linarith
  have hmem : b ∈ Icc (f u) (f z) := by
    rw [hgraph, hfix z huz]
    exact ⟨hb, hbz⟩
  have him : b ∈ f '' Icc u z :=
    intermediate_value_Icc huz' hc.continuousOn hmem
  obtain ⟨a, ha, he⟩ := him
  exact ⟨a, ha.1, he⟩

/-- **The collar map.**  If `τ₁`, `τ₂` have values in `[0, η / 2]` and Lipschitz constants at most
`η / 2`, `0 < η ≤ 1 / 100`, and `φ` is `1` for `s ≤ 0`, `0` for `s ≥ 1`, with values in `[0, 1]` and
Lipschitz constant `2`, then with `w = √η` the map takes the region above the graph of `τ₁`
bijectively to the region above the graph of `τ₂` and the first graph to the second.  It is the
identity above the collar, moves points by at most `η`, and changes the difference of the heights of two points
by at most `5 √η` times the sum of their distance in `X` and the difference of their heights. -/
theorem collarMap_spec {X : Type*} [PseudoMetricSpace X] {τ₁ τ₂ : X → ℝ} {φ : ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 100) (h₁ : ∀ x, τ₁ x ∈ Icc 0 (η / 2)) (h₂ : ∀ x, τ₂ x ∈ Icc 0 (η / 2))
    (hL₁ : ∀ x y, |τ₁ x - τ₁ y| ≤ η / 2 * dist x y) (hL₂ : ∀ x y, |τ₂ x - τ₂ y| ≤ η / 2 * dist x y)
    (hφ1 : ∀ s ≤ 0, φ s = 1) (hφ0 : ∀ s, 1 ≤ s → φ s = 0) (hφ : ∀ s, φ s ∈ Icc 0 1)
    (hφL : ∀ s t, |φ s - φ t| ≤ 2 * |s - t|) :
    BijOn (collarMap τ₁ τ₂ φ √η) {q | τ₁ q.1 ≤ q.2} {q | τ₂ q.1 ≤ q.2} ∧
    (∀ x, collarMap τ₁ τ₂ φ √η (x, τ₁ x) = (x, τ₂ x)) ∧
    (∀ q : X × ℝ, τ₁ q.1 + √η ≤ q.2 → collarMap τ₁ τ₂ φ √η q = q) ∧
    (∀ q : X × ℝ, |(collarMap τ₁ τ₂ φ √η q).2 - q.2| ≤ η) ∧
    ∀ p q : X × ℝ, |((collarMap τ₁ τ₂ φ √η p).2 - (collarMap τ₁ τ₂ φ √η q).2) - (p.2 - q.2)| ≤
      5 * √η * (dist p.1 q.1 + |p.2 - q.2|) := by
  have hw : 0 < √η := Real.sqrt_pos.2 hη
  have hw2 : √η * √η = η := Real.mul_self_sqrt hη.le
  have hw10 : √η ≤ 1 / 10 := by
    nlinarith only [hw2, hη1, sq_nonneg (√η - 1 / 10)]
  let σ : X → ℝ := fun x => τ₂ x - τ₁ x
  let f : X → ℝ → ℝ := fun x a => (collarMap τ₁ τ₂ φ √η (x, a)).2
  have hσ (x : X) : |σ x| ≤ η / 2 := by
    dsimp [σ]
    exact abs_le.mpr
      ⟨by linarith only [(h₂ x).1, (h₁ x).2],
       by linarith only [(h₂ x).2, (h₁ x).1]⟩
  have hσL (x y : X) : |σ x - σ y| ≤ η * dist x y := by
    obtain ⟨hl₁, hu₁⟩ := abs_le.mp (hL₁ x y)
    obtain ⟨hl₂, hu₂⟩ := abs_le.mp (hL₂ x y)
    dsimp [σ]
    calc
      |τ₂ x - τ₁ x - (τ₂ y - τ₁ y)| ≤
          η / 2 * dist x y + η / 2 * dist x y :=
        abs_le.mpr
          ⟨by linarith only [hl₂, hu₁], by linarith only [hu₂, hl₁]⟩
      _ = η * dist x y := by ring
  have hgraph (x : X) : f x (τ₁ x) = τ₂ x := by
    dsimp [f, collarMap]
    rw [sub_self, zero_div, hφ1 0 le_rfl, mul_one]
    ring
  have hfix (x : X) (a : ℝ) (ha : τ₁ x + √η ≤ a) : f x a = a := by
    have hh : 1 ≤ (a - τ₁ x) / √η := by
      apply (le_div_iff₀ hw).2
      linarith
    dsimp [f, collarMap]
    rw [hφ0 _ hh, mul_zero, add_zero]
  have hdiff (x y : X) (a b : ℝ) :
      |(f x a - f y b) - (a - b)| ≤
        5 * √η * (dist x y + |a - b|) := by
    have hshift (c e : ℝ) : (a + c - (b + e)) - (a - b) = c - e := by
      ring
    dsimp [f, collarMap]
    rw [hshift]
    exact collar_estimate a b hw hw2 hw10 dist_nonneg
      (hσL x y) (hσ y) (hL₁ x y) hφ hφL
  have hfiber (x : X) :
      StrictMono (f x) ∧ ∀ b, τ₂ x ≤ b → ∃ a, τ₁ x ≤ a ∧ f x a = b := by
    refine collar_fiber hw (hgraph x) (hfix x) ?_
    intro a b
    have he := hdiff x x a b
    rw [dist_self, zero_add] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hw10]) (abs_nonneg _))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, a⟩ ha
    change τ₁ x ≤ a at ha
    change τ₂ x ≤ f x a
    rw [← hgraph x]
    exact (hfiber x).1.monotone ha
  · rintro ⟨x, a⟩ _ ⟨y, b⟩ _ he
    change (x, f x a) = (y, f y b) at he
    have hxy : x = y := congrArg Prod.fst he
    subst y
    have hab : a = b := (hfiber x).1.injective (congrArg Prod.snd he)
    rw [hab]
  · rintro ⟨x, b⟩ hb
    change τ₂ x ≤ b at hb
    obtain ⟨a, ha, he⟩ := (hfiber x).2 b hb
    exact ⟨(x, a), ha, Prod.ext rfl he⟩
  · intro x
    exact Prod.ext rfl (hgraph x)
  · rintro ⟨x, a⟩ ha
    exact Prod.ext rfl (hfix x a ha)
  · rintro ⟨x, a⟩
    change |a + σ x * φ ((a - τ₁ x) / √η) - a| ≤ η
    rw [add_sub_cancel_left, abs_mul]
    have hp := hφ ((a - τ₁ x) / √η)
    rw [abs_of_nonneg hp.1]
    calc
      |σ x| * φ ((a - τ₁ x) / √η) ≤ η / 2 * 1 :=
        mul_le_mul (hσ x) hp.2 hp.1 (by linarith)
      _ ≤ η := by linarith
  · intro p q
    exact hdiff p.1 q.1 p.2 q.2

end FreeBoundaryYau
