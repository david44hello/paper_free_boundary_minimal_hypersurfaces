-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hausdorff content

Two facts in the dimension reduction (proof of Theorem 3.3, Step 5, and Section 3.2).
-/

@[expose] public section

open Set Metric
open scoped ENNReal

namespace FreeBoundaryYau

private lemma content_le_cover {X : Type*} [PseudoEMetricSpace X] {s : ℝ}
    {A : Set X} (t : ℕ → Set X) (ht : A ⊆ ⋃ i, t i) :
    hausdorffContent s A ≤ ∑' i, ediam (t i) ^ s := by
  unfold hausdorffContent
  exact iInf_le_of_le t (iInf_le_of_le ht le_rfl)

private lemma content_error_budget {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a : ℝ≥0∞, 0 < a ∧ ∃ e : ℕ → ℝ≥0∞,
      (∀ i, 0 < e i) ∧ a + (∑' i, e i) ≤ ε := by
  let f : ℕ → ℝ≥0∞ :=
    Nat.rec (motive := fun _ => ℝ≥0∞) ε (fun _ a => a / 2)
  have hf (n : ℕ) : f (n + 1) + f (n + 1) = f n :=
    ENNReal.add_halves (f n)
  have hp (n : ℕ) : 0 < f n := by
    induction n with
    | zero => exact hε
    | succ n ih =>
      by_contra hn
      have hz : f (n + 1) = 0 := le_antisymm (le_of_not_gt hn) bot_le
      apply ih.ne'
      rw [← hf n, hz, zero_add]
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, f (i + 1 + 1)) + f (n + 1) = f 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, hf (n + 1)]
      exact ih
  have hrem : (∑' i : ℕ, f (i + 1 + 1)) ≤ f 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    exact (le_add_of_nonneg_right (hp (n + 1)).le).trans (hsum n).le
  refine ⟨f 1, hp 1, fun i => f (i + 1 + 1), fun i => hp (i + 1 + 1), ?_⟩
  exact (add_le_add le_rfl hrem).trans (hf 0).le

private lemma content_ediam_thickening_bound {X : Type*} [PseudoMetricSpace X]
    (A : Set X) (r : ℝ) :
    ediam (thickening r A) ≤ ENNReal.ofReal r + ediam A + ENNReal.ofReal r := by
  apply ediam_le
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := mem_thickening_iff.mp hx
  obtain ⟨v, hv, hyv⟩ := mem_thickening_iff.mp hy
  have hxu' : edist x u ≤ ENNReal.ofReal r := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hxu.le
  have hvy' : edist v y ≤ ENNReal.ofReal r := by
    rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hyv.le
  calc
    edist x y ≤ edist x v + edist v y := edist_triangle _ _ _
    _ ≤ (edist x u + edist u v) + edist v y :=
      add_le_add (edist_triangle _ _ _) le_rfl
    _ ≤ ENNReal.ofReal r + ediam A + ENNReal.ofReal r :=
      add_le_add (add_le_add hxu' (edist_le_ediam_of_mem hu hv)) hvy'

private lemma content_rpow_enlarge {s : ℝ} (hs : 0 < s)
    (a : ℝ≥0∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧
      (ENNReal.ofReal r + a + ENNReal.ofReal r) ^ s ≤ a ^ s + η := by
  by_cases hp : a ^ s = ⊤
  · refine ⟨1, one_pos, ?_⟩
    rw [hp, top_add]
    exact le_top
  have ha : a ≠ ⊤ := by
    intro h
    apply hp
    rw [h, ENNReal.top_rpow_of_pos hs]
  have ha₀ : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  let F : ℝ → ℝ≥0∞ :=
    fun r => ENNReal.ofReal ((r + a.toReal + r) ^ s)
  have hb : Continuous (fun r : ℝ => r + a.toReal + r) := by
    exact (continuous_id.add continuous_const).add continuous_id
  have hc : Continuous (fun r : ℝ => (r + a.toReal + r) ^ s) :=
    hb.rpow_const (fun _ => Or.inr hs.le)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp hc
  have ho : IsOpen {r : ℝ | F r < a ^ s + η} :=
    isOpen_lt hF continuous_const
  have hzero : F 0 < a ^ s + η := by
    unfold F
    rw [zero_add, add_zero, ← ENNReal.ofReal_rpow_of_nonneg ha₀ hs.le,
      ENNReal.ofReal_toReal ha]
    exact ENNReal.lt_add_right hp hη.ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho 0 hzero
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  have hmem : r ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
    exact hrδ
  have hlt : F r < a ^ s + η := hball hmem
  have hbase : 0 ≤ r + a.toReal + r :=
    add_nonneg (add_nonneg hr.le ha₀) hr.le
  unfold F at hlt
  rw [← ENNReal.ofReal_rpow_of_nonneg hbase hs.le,
    ENNReal.ofReal_add (add_nonneg hr.le ha₀) hr.le,
    ENNReal.ofReal_add hr.le ha₀, ENNReal.ofReal_toReal ha] at hlt
  exact ⟨r, hr, hlt.le⟩

private lemma content_enlarge_set {X : Type*} [PseudoMetricSpace X]
    {s : ℝ} (hs : 0 < s) (A : Set X) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ediam (thickening r A) ^ s ≤ ediam A ^ s + η := by
  obtain ⟨r, hr, h⟩ := content_rpow_enlarge hs (ediam A) hη
  exact ⟨r, hr, (ENNReal.rpow_le_rpow
    (content_ediam_thickening_bound A r) hs.le).trans h⟩

/-- **Upper semicontinuity on compact sets.**  For `s > 0` the content of dimension `s` of a small neighborhood of
a compact set is at most a little larger than the content of the set. -/
theorem exists_content_thickening_le {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs : 0 < s)
    {K : Set X} (hK : IsCompact K) (hfin : hausdorffContent s K ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ hausdorffContent s (thickening δ K) ≤ hausdorffContent s K + ε := by
  obtain ⟨a, ha, e, he, hbudget⟩ := content_error_budget hε
  have hlt : hausdorffContent s K < hausdorffContent s K + a :=
    ENNReal.lt_add_right hfin ha.ne'
  unfold hausdorffContent at hlt
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcover, hcost⟩ := iInf_lt_iff.mp ht
  choose r hr hdiam using fun i => content_enlarge_set hs (t i) (he i)
  let U : ℕ → Set X := fun i => thickening (r i) (t i)
  have hopen : IsOpen (⋃ i, U i) := by
    apply isOpen_iUnion
    intro i
    unfold U
    apply isOpen_thickening
  have hsub : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    exact mem_thickening_iff.mpr ⟨x, hi, by simpa using hr i⟩
  have hneigh : ∃ δ : ℝ, 0 < δ ∧ thickening δ K ⊆ ⋃ i, U i := by
    apply hK.exists_thickening_subset_open <;> assumption
  obtain ⟨δ, hδ, hδU⟩ := hneigh
  refine ⟨δ, hδ, ?_⟩
  calc
    hausdorffContent s (thickening δ K)
        ≤ ∑' i, ediam (U i) ^ s := content_le_cover U hδU
    _ ≤ ∑' i, (ediam (t i) ^ s + e i) := ENNReal.tsum_le_tsum hdiam
    _ = (∑' i, ediam (t i) ^ s) + ∑' i, e i := ENNReal.tsum_add
    _ ≤ (hausdorffContent s K + a) + ∑' i, e i :=
      add_le_add hcost.le le_rfl
    _ = hausdorffContent s K + (a + ∑' i, e i) := add_assoc _ _ _
    _ ≤ hausdorffContent s K + ε := add_le_add le_rfl hbudget

private lemma content_le_finite_balls {X : Type*} [PseudoMetricSpace X]
    {ι : Type*} [Fintype ι] {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    {K : Set X} (p : ι → X)
    (hcover : ∀ x ∈ K, ∃ i, dist x (p i) ≤ R) :
    hausdorffContent s K ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * R) ^ s) := by
  classical
  let e := Fintype.equivFin ι
  let t : ℕ → Set X := fun n =>
    if h : n < Fintype.card ι then closedBall (p (e.symm ⟨n, h⟩)) R else ∅
  have ht : K ⊆ ⋃ n, t n := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    refine mem_iUnion.mpr ⟨(e i).val, ?_⟩
    unfold t
    rw [dif_pos (e i).isLt]
    change x ∈ closedBall (p (e.symm (e i))) R
    rw [Equiv.symm_apply_apply]
    exact mem_closedBall.mpr hi
  have hd (i : ι) :
      ediam (closedBall (p i) R) ≤ ENNReal.ofReal (2 * R) := by
    apply ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [two_mul]
    refine (dist_triangle x (p i) y).trans (add_le_add (mem_closedBall.mp hx) ?_)
    rw [dist_comm]
    exact mem_closedBall.mp hy
  calc
    hausdorffContent s K ≤ ∑' n, ediam (t n) ^ s := content_le_cover t ht
    _ = ∑ n ∈ Finset.range (Fintype.card ι), ediam (t n) ^ s := by
      apply tsum_eq_sum
      intro n hn
      have h : ¬n < Fintype.card ι := by simpa using hn
      simp [t, h, ENNReal.zero_rpow_of_pos hs]
    _ ≤ ∑ _n ∈ Finset.range (Fintype.card ι), (ENNReal.ofReal (2 * R)) ^ s := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h := Finset.mem_range.mp hn
      unfold t
      rw [dif_pos h]
      exact ENNReal.rpow_le_rpow (hd _) hs.le
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * R) ^ s) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]

private lemma content_scalar_grid {a : ℝ} (ha : |a| ≤ 2)
    {m : ℕ} (hm : 0 < m) :
    ∃ k : Fin (4 * m + 1),
      |a - ((k.val : ℝ) / (m : ℝ) - 2)| ≤ 1 / (m : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let k : ℕ := ⌊(a + 2) * (m : ℝ)⌋₊
  have h₁ : (k : ℝ) ≤ (a + 2) * (m : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) hm'.le)
  have h₂ : (a + 2) * (m : ℝ) < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk : k ≤ 4 * m := by
    have h : (k : ℝ) ≤ 4 * (m : ℝ) :=
      h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hm'.le)
    exact_mod_cast h
  refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  change |a - ((k : ℝ) / (m : ℝ) - 2)| ≤ 1 / (m : ℝ)
  have h₃ := (div_le_iff₀ hm').mpr h₁
  have h₄ := (lt_div_iff₀ hm').mpr h₂
  rw [add_div] at h₄
  have hpos : 0 < 1 / (m : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma content_orthonormal_grid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n m : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (hm : 0 < m) :
    ∃ p : (Fin n → Fin (4 * m + 1)) → E,
      ∀ y : E, ‖y‖ ≤ 2 →
        ∃ z, dist y (p z) ≤ (n : ℝ) * (1 / (m : ℝ)) := by
  classical
  let q : Fin (4 * m + 1) → ℝ := fun k => (k.val : ℝ) / (m : ℝ) - 2
  let p : (Fin n → Fin (4 * m + 1)) → E :=
    fun z => ∑ i, q (z i) • b i
  refine ⟨p, ?_⟩
  intro y hy
  have hcoeff (i : Fin n) : |b.repr y i| ≤ 2 := by
    rw [b.repr_apply_apply, ← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    exact hy
  choose z hz using fun i => content_scalar_grid (hcoeff i) hm
  refine ⟨z, ?_⟩
  calc
    dist y (p z) = ‖∑ i, (b.repr y i - q (z i)) • b i‖ := by
      rw [dist_eq_norm]
      simp only [sub_smul, Finset.sum_sub_distrib, b.sum_repr, p]
    _ ≤ ∑ _i : Fin n, 1 / (m : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
      exact hz i
    _ = (n : ℝ) * (1 / (m : ℝ)) := by
      simp [nsmul_eq_mul]

private lemma content_near_subspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {j m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s)
    (L : Submodule ℝ E) (hL : Module.finrank ℝ L ≤ j)
    {K : Set E} (hK : K ⊆ closedBall 0 1)
    (hnear : ∀ x ∈ K, infDist x (L : Set E) < 1 / (m : ℝ)) :
    hausdorffContent s K ≤ ENNReal.ofReal
      ((4 * (m : ℝ) + 1) ^ (Module.finrank ℝ L) *
        (2 * (((j : ℝ) + 1) * (1 / (m : ℝ)))) ^ s) := by
  classical
  let n := Module.finrank ℝ L
  let R : ℝ := ((j : ℝ) + 1) * (1 / (m : ℝ))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from hm)
  have hsmall : 1 / (m : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hm').mpr
    simpa using hm₁
  have hR : 0 ≤ R := by
    unfold R
    positivity
  obtain ⟨p, hp⟩ := content_orthonormal_grid (stdOrthonormalBasis ℝ L) hm
  have hcov : ∀ x ∈ K, ∃ z : Fin n → Fin (4 * m + 1),
      dist x (p z : E) ≤ R := by
    intro x hx
    have hne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hne).mp (hnear x hx)
    have hx₁ : dist x 0 ≤ 1 := mem_closedBall.mp (hK hx)
    have hy₂ : ‖(⟨y, hy⟩ : L)‖ ≤ 2 := by
      change ‖y‖ ≤ 2
      have htri := dist_triangle y x 0
      rw [dist_zero_right y, dist_comm y x] at htri
      linarith
    obtain ⟨z, hz⟩ := hp ⟨y, hy⟩ hy₂
    have hz' : dist y (p z : E) ≤ (n : ℝ) * (1 / (m : ℝ)) := hz
    have hnj : (n : ℝ) ≤ j := by exact_mod_cast hL
    have hmul := mul_le_mul_of_nonneg_right hnj
      (show 0 ≤ 1 / (m : ℝ) by positivity)
    refine ⟨z, ?_⟩
    calc
      dist x (p z : E) ≤ dist x y + dist y (p z : E) :=
        dist_triangle _ _ _
      _ ≤ 1 / (m : ℝ) + (j : ℝ) * (1 / (m : ℝ)) :=
        add_le_add hxy.le (hz'.trans hmul)
      _ = R := by unfold R; ring
  have h := content_le_finite_balls hs hR
    (K := K) (fun z : Fin n → Fin (4 * m + 1) => (p z : E)) hcov
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  push_cast at h
  exact h

private lemma content_grid_scale {j : ℕ} {s : ℝ} (hs : (j : ℝ) < s)
    {c₀ : ℝ≥0∞} (hc₀ : 0 < c₀) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, n ≤ j →
      ENNReal.ofReal ((4 * (m : ℝ) + 1) ^ n *
        (2 * (((j : ℝ) + 1) * (1 / (m : ℝ)))) ^ s) < c₀ := by
  obtain ⟨b, hb, hbc⟩ := exists_between hc₀
  have hbtop : b ≠ ⊤ := (lt_of_lt_of_le hbc le_top).ne
  let c : ℝ := b.toReal
  have hc : 0 < c := ENNReal.toReal_pos hb.ne' hbtop
  let A : ℝ := 5 ^ j * (2 * ((j : ℝ) + 1)) ^ s
  have hA : 0 < A := by
    unfold A
    positivity
  have ht : 0 < s - (j : ℝ) := sub_pos.mpr hs
  obtain ⟨m, hm⟩ := exists_nat_gt
    (max 1 ((A / c) ^ (s - (j : ℝ))⁻¹))
  obtain ⟨hm₁, hm₂⟩ := max_lt_iff.mp hm
  have hm' : (0 : ℝ) < m := lt_trans zero_lt_one hm₁
  have hmnat : 0 < m := by exact_mod_cast hm'
  have hpower : A ≤ c * (m : ℝ) ^ (s - (j : ℝ)) := by
    have h := Real.rpow_le_rpow
      (show 0 ≤ (A / c) ^ (s - (j : ℝ))⁻¹ by positivity) hm₂.le ht.le
    rw [← Real.rpow_mul (div_nonneg hA.le hc.le),
      inv_mul_cancel₀ ht.ne', Real.rpow_one] at h
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp h
  have hfactor : (m : ℝ) ^ s =
      (m : ℝ) ^ (s - (j : ℝ)) * (m : ℝ) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hm', sub_add_cancel]
  refine ⟨m, hmnat, ?_⟩
  intro n hnj
  have hcard : (4 * (m : ℝ) + 1) ^ n ≤ (5 * (m : ℝ)) ^ j := by
    calc
      (4 * (m : ℝ) + 1) ^ n ≤ (5 * (m : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ (5 * (m : ℝ)) ^ j :=
        pow_le_pow_right₀ (by linarith) hnj
  have hcost : (4 * (m : ℝ) + 1) ^ n *
      (2 * (((j : ℝ) + 1) * (1 / (m : ℝ)))) ^ s ≤ c := by
    calc
      (4 * (m : ℝ) + 1) ^ n * (2 * (((j : ℝ) + 1) * (1 / (m : ℝ)))) ^ s
          ≤ (5 * (m : ℝ)) ^ j * (2 * (((j : ℝ) + 1) * (1 / (m : ℝ)))) ^ s :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (5 * (m : ℝ)) ^ j * ((2 * ((j : ℝ) + 1)) / (m : ℝ)) ^ s := by
        rw [show 2 * (((j : ℝ) + 1) * (1 / (m : ℝ))) =
          (2 * ((j : ℝ) + 1)) / (m : ℝ) by ring]
      _ = (A * (m : ℝ) ^ j) / (m : ℝ) ^ s := by
        unfold A
        rw [mul_pow, Real.div_rpow (by positivity) hm'.le]
        ring
      _ ≤ c := by
        apply (div_le_iff₀ (show 0 < (m : ℝ) ^ s by positivity)).mpr
        rw [hfactor, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpower (by positivity)
  calc
    ENNReal.ofReal ((4 * (m : ℝ) + 1) ^ n *
        (2 * (((j : ℝ) + 1) * (1 / (m : ℝ)))) ^ s)
        ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hcost
    _ = b := ENNReal.ofReal_toReal hbtop
    _ < c₀ := hbc

private lemma content_finrank_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (u : Fin n → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ n := by
  classical
  have h : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤
      Fintype.card (Fin n) := by
    first
    | apply finrank_range_le_card
    | apply Module.finrank_range_le_card
    | apply finrank_span_range_le_card
    | let t := Finset.univ.image u
      have ht : (↑t : Set E) = Set.range u := by simp [t]
      rw [← ht]
      have hcard : t.card ≤ Fintype.card (Fin n) := by
        simpa using (Finset.card_image_le (f := u) (s := Finset.univ))
      refine le_trans ?_ hcard
      first
      | apply finrank_span_le_card
      | apply Module.finrank_span_le_card
  simpa using h

private lemma content_choose_sequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {j : ℕ} {ρ : ℝ} {K : Set E}
    (hstep : ∀ n : ℕ, n ≤ j → ∀ u : Fin n → E,
      ∃ x ∈ K, ρ ≤ infDist x (Submodule.span ℝ (Set.range u) : Set E)) :
    ∃ v : Fin (j + 1) → E, (∀ i, v i ∈ K) ∧
      ∀ i, ρ ≤ infDist (v i) (Submodule.span ℝ (v '' {k | k < i}) : Set E) := by
  have aux : ∀ n : ℕ, n ≤ j + 1 → ∃ v : ℕ → E,
      ∀ i : ℕ, i < n → v i ∈ K ∧
        ρ ≤ infDist (v i)
          (Submodule.span ℝ (Set.range (fun k : Fin i => v k.val)) : Set E) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_⟩
      intro i hi
      exact (Nat.not_lt_zero i hi).elim
    | succ n ih =>
      intro hn
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨x, hx, hdist⟩ := hstep n (by omega) (fun k => u k.val)
      let v : ℕ → E := fun i => if i < n then u i else x
      refine ⟨v, ?_⟩
      intro i hi
      have heq : (fun k : Fin i => v k.val) = (fun k : Fin i => u k.val) := by
        funext k
        have hk : k.val < n := lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ hi)
        exact if_pos hk
      rw [heq]
      by_cases hil : i < n
      · rw [show v i = u i from if_pos hil]
        exact hu i hil
      · have hie : i = n := by omega
        subst i
        rw [show v n = x from if_neg (lt_irrefl n)]
        exact ⟨hx, hdist⟩
  obtain ⟨v, hv⟩ := aux (j + 1) le_rfl
  refine ⟨fun i => v i.val, fun i => (hv i.val i.isLt).1, ?_⟩
  intro i
  have himage :
      (fun k : Fin (j + 1) => v k.val) '' {k | k < i} =
        Set.range (fun k : Fin i.val => v k.val) := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k.val, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k.val, lt_trans k.isLt i.isLt⟩, k.isLt, rfl⟩
  rw [himage]
  exact (hv i.val i.isLt).2

/-- **Quantitative linear independence.**  If `s > j` and `c₀ > 0`, then a subset of the unit ball with content at
least `c₀` contains `j + 1` vectors such that each of them has at least the distance `ρ > 0` from the span
of the earlier ones, where `ρ` depends only on the dimension, on `s`, `j` and `c₀`. -/
theorem exists_independent_vectors {d j : ℕ} {s : ℝ} (hs : (j : ℝ) < s) {c₀ : ℝ≥0∞} (hc₀ : 0 < c₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)), K ⊆ closedBall 0 1 →
      c₀ ≤ hausdorffContent s K → ∃ v : Fin (j + 1) → EuclideanSpace ℝ (Fin d), (∀ i, v i ∈ K) ∧
        ∀ i, ρ ≤ infDist (v i) (Submodule.span ℝ (v '' {k | k < i}) : Set _) := by
  obtain ⟨m, hm, hscale⟩ := content_grid_scale hs hc₀
  have hs₀ : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg j) hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  intro K hK hcontent
  apply content_choose_sequence
  intro n hn u
  let L := Submodule.span ℝ (Set.range u)
  have hL : Module.finrank ℝ L ≤ j := (content_finrank_span u).trans hn
  by_contra hnone
  have hnear : ∀ x ∈ K, infDist x (L : Set _) < 1 / (m : ℝ) := by
    intro x hx
    exact lt_of_not_ge fun h => hnone ⟨x, hx, h⟩
  have hupper := content_near_subspace hm hs₀ L hL hK hnear
  exact (not_lt_of_ge hcontent) (lt_of_le_of_lt hupper (hscale _ hL))

end FreeBoundaryYau
