-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Iteration of the covering step

The proof of Lemma 4.1: a covering of the bad set of scale `R` in every ball of radius `R` by smaller
balls with a decay of the sum of the powers of the radii gives a covering of the bad set of scale `r` by
at most `C r ^ (-d)` balls of radius `r`.
-/

@[expose] public section

open Set Metric

namespace FreeBoundaryYau

private def HasBallCover {X : Type*} [PseudoMetricSpace X]
    (K A : Set X) (r M : ℝ) : Prop :=
  ∃ t : Finset X, (∀ y ∈ t, y ∈ K) ∧ (t.card : ℝ) ≤ M ∧
    A ⊆ ⋃ y ∈ t, ball y r

private lemma mergeBallCovers {X ι : Type*} [PseudoMetricSpace X]
    (K F : Set X) (r : ℝ) (s : Finset ι) (U : ι → Set X) (w : ι → ℝ)
    (h : ∀ i ∈ s, HasBallCover K (F ∩ U i) r (w i)) :
    HasBallCover K (F ∩ (⋃ i ∈ s, U i)) r (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, ?_, ?_⟩ <;> simp
  | @insert i s hi ih =>
    obtain ⟨t, htK, htcard, htcov⟩ :=
      h i (Finset.mem_insert_self i s)
    obtain ⟨u, huK, hucard, hucov⟩ :=
      ih (fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))
    refine ⟨t ∪ u, ?_, ?_, ?_⟩
    · intro y hy
      exact (Finset.mem_union.mp hy).elim (htK y) (huK y)
    · rw [Finset.sum_insert hi]
      calc
        ((t ∪ u).card : ℝ) ≤ ((t.card + u.card : ℕ) : ℝ) := by
          apply Nat.cast_le.mpr
          apply Finset.card_union_le
        _ ≤ w i + ∑ j ∈ s, w j := by
          rw [Nat.cast_add]
          exact add_le_add htcard hucard
    · intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx.2
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (htcov ⟨hx.1, hxj⟩)
        exact mem_iUnion₂.mpr ⟨y, Finset.mem_union.mpr (Or.inl hy), hxy⟩
      · have hxs : x ∈ ⋃ j ∈ s, U j :=
          mem_iUnion₂.mpr ⟨j, hjs, hxj⟩
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hucov ⟨hx.1, hxs⟩)
        exact mem_iUnion₂.mpr ⟨y, Finset.mem_union.mpr (Or.inr hy), hxy⟩

/-- **Iteration of the covering step.**  Let `E r` be subsets of the compact set `K` that increase with `r`.
Suppose that for all `0 < R ≤ R₀` and `x ∈ K` finitely many balls with centers in `K` and radii `θ y R` cover
`E R ∩ B_R(x)`, where `b ≤ θ y ≤ 1 / 4` and `∑ θ y ^ d ≤ 1 / 2`, with `b, d > 0`.  Then for `0 < r ≤ R₀` at
most `C r ^ (-d)` balls of radius `r` with centers in `K` cover `E r`. -/
theorem exists_cover_of_decay {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {E : ℝ → Set X} (hE : ∀ r, E r ⊆ K) (hmono : ∀ r R, 0 < r → r ≤ R → E r ⊆ E R)
    {d b R₀ : ℝ} (hd : 0 < d) (hb : 0 < b) (hR₀ : 0 < R₀)
    (hdecay : ∀ R ∈ Ioc 0 R₀, ∀ x ∈ K, ∃ (t : Finset X) (θ : X → ℝ), (∀ y ∈ t, y ∈ K) ∧
      (∀ y ∈ t, b ≤ θ y ∧ θ y ≤ 1 / 4) ∧ E R ∩ ball x R ⊆ ⋃ y ∈ t, ball y (θ y * R) ∧
      ∑ y ∈ t, θ y ^ d ≤ 1 / 2) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 R₀, ∃ t : Finset X, (∀ y ∈ t, y ∈ K) ∧ (t.card : ℝ) ≤ C * r ^ (-d) ∧
      E r ⊆ ⋃ y ∈ t, ball y r := by
  classical
  have hcover : K ⊆ ⋃ x : K, ball (x : X) R₀ := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hR₀⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => ball (x : X) R₀) (fun _ => isOpen_ball) hcover
  refine ⟨(s.card : ℝ) * (R₀ / b) ^ d, ?_⟩
  intro r hr
  have hrpos : 0 < r := hr.1
  have hbr : 0 < b * r := mul_pos hb hrpos
  rcases (E r).eq_empty_or_nonempty with hempty | ⟨z, hz⟩
  · refine ⟨∅, by simp, ?_, by simp [hempty]⟩
    rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_pos hR₀ hb).le d))
      (Real.rpow_nonneg hrpos.le (-d))
  have hb1 : b ≤ 1 := by
    obtain ⟨t, θ, _, hθ, hcov, _⟩ := hdecay r hr z (hE r hz)
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hcov ⟨hz, mem_ball_self hrpos⟩)
    exact (hθ y hy).1.trans ((hθ y hy).2.trans (by norm_num))
  have hbr₀ : b * r ≤ R₀ :=
    (mul_le_of_le_one_left hrpos.le hb1).trans hr.2
  have small : ∀ R : ℝ, b * r ≤ R → R ≤ r → ∀ x ∈ K,
      HasBallCover K (E r ∩ ball x R) r ((R / (b * r)) ^ d) := by
    intro R hlo hhi x hx
    refine ⟨{x}, ?_, ?_, ?_⟩
    · simpa using hx
    · rw [Finset.card_singleton, Nat.cast_one]
      have hq : 1 ≤ R / (b * r) := by
        rw [le_div_iff₀ hbr, one_mul]
        exact hlo
      exact Real.one_le_rpow hq hd.le
    · intro y hy
      exact mem_iUnion₂.mpr
        ⟨x, Finset.mem_singleton_self x, ball_subset_ball hhi hy.2⟩
  have localCover : ∀ k : ℕ, ∀ R : ℝ, b * r ≤ R → R ≤ R₀ →
      R ≤ 4 ^ k * r → ∀ x ∈ K,
      HasBallCover K (E r ∩ ball x R) r ((R / (b * r)) ^ d) := by
    intro k
    induction k with
    | zero =>
      intro R hlo _ hbound
      exact small R hlo (by simpa only [pow_zero, one_mul] using hbound)
    | succ k ih =>
      intro R hlo htop hbound x hx
      rcases le_or_gt R r with hsmall | hlarge
      · exact small R hlo hsmall x hx
      have hRpos : 0 < R := hrpos.trans hlarge
      have hq : 0 ≤ R / (b * r) := (div_pos hRpos hbr).le
      obtain ⟨u, θ, huK, hθ, hcov, hsum⟩ :=
        hdecay R ⟨hRpos, htop⟩ x hx
      have hchildren : ∀ y ∈ u,
          HasBallCover K (E r ∩ ball y (θ y * R)) r
            (θ y ^ d * (R / (b * r)) ^ d) := by
        intro y hy
        have hθpos : 0 < θ y := hb.trans_le (hθ y hy).1
        have hylo : b * r ≤ θ y * R :=
          mul_le_mul (hθ y hy).1 hlarge.le hrpos.le hθpos.le
        have hyR : θ y * R ≤ R :=
          mul_le_of_le_one_left hRpos.le ((hθ y hy).2.trans (by norm_num))
        have hybound : θ y * R ≤ 4 ^ k * r := by
          calc
            θ y * R ≤ 1 / 4 * R :=
              mul_le_mul_of_nonneg_right (hθ y hy).2 hRpos.le
            _ ≤ 1 / 4 * (4 ^ (k + 1) * r) :=
              mul_le_mul_of_nonneg_left hbound (by norm_num)
            _ = 4 ^ k * r := by
              rw [pow_succ]
              ring
        rw [← Real.mul_rpow hθpos.le hq, ← mul_div_assoc]
        exact ih (θ y * R) hylo (hyR.trans htop) hybound y (huK y hy)
      obtain ⟨t, htK, htcard, htcov⟩ :=
        mergeBallCovers K (E r) r u (fun y => ball y (θ y * R))
          (fun y => θ y ^ d * (R / (b * r)) ^ d) hchildren
      refine ⟨t, htK, htcard.trans ?_, ?_⟩
      · rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hq d)
          (hsum.trans (by norm_num))
      · intro y hy
        exact htcov ⟨hy.1, hcov ⟨hmono r R hrpos hlarge.le hy.1, hy.2⟩⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R₀ / r)
    (show (1 : ℝ) < 4 by norm_num)
  have hk' : R₀ ≤ (4 : ℝ) ^ k * r :=
    ((div_lt_iff₀ hrpos).mp hk).le
  obtain ⟨t, htK, htcard, htcov⟩ :=
    mergeBallCovers K (E r) r s (fun x : K => ball (x : X) R₀)
      (fun _ => (R₀ / (b * r)) ^ d)
      (fun x _ => localCover k R₀ hbr₀ le_rfl hk' x.val x.property)
  refine ⟨t, htK, htcard.trans ?_, ?_⟩
  · apply le_of_eq
    rw [Finset.sum_const, nsmul_eq_mul, ← div_div,
      Real.div_rpow (div_pos hR₀ hb).le hrpos.le,
      Real.rpow_neg hrpos.le,
      div_eq_mul_inv ((R₀ / b) ^ d) (r ^ d), mul_assoc]
  · intro y hy
    exact htcov ⟨hy, hs (hE r hy)⟩

end FreeBoundaryYau
