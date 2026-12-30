-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The counting contradiction at the end of the proof of Theorem 1.1

Finitely many arithmetic progressions with common differences greater than one leave gaps longer
than one, and such gaps recur within a bounded distance.  So a sequence in the union of the
progressions whose consecutive gaps are at least one grows at least like `(1 + δ) p`.
-/

@[expose] public section

open Filter Topology Set

namespace FreeBoundaryYau

variable {ι : Type*} [Fintype ι]

/-- `t` lies within `η` of every lattice `α i ℤ`. -/
def IsReturn (α : ι → ℝ) (η t : ℝ) : Prop := ∀ i, ∃ m : ℤ, |t - m * α i| < η

/-- The simultaneous return times of the diagonal flow on the torus `∏ i, ℝ / α i ℤ` have bounded
gaps. -/
theorem exists_return_mem_Icc (α : ι → ℝ) (hα : ∀ i, 0 < α i) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ a : ℝ, ∃ t ∈ Icc a (a + L), IsReturn α η t := by
  classical
  have : ∀ i, Fact (0 < α i) := fun i => ⟨hα i⟩
  let flow : ℝ → ∀ i, AddCircle (α i) := fun t i => (t : AddCircle (α i))
  have htb : TotallyBounded (range flow) :=
    (isCompact_univ (X := ∀ i, AddCircle (α i))).totallyBounded.subset (subset_univ _)
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := Metric.finite_approx_of_totallyBounded htb η hη
  choose! back hback using fun y (hy : y ∈ F) => hFsub hy
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ F, |back y| ≤ M := by
    obtain ⟨M, hM⟩ := (hFfin.image fun y => |back y|).bddAbove
    exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
  refine ⟨2 * |M| + 1, by positivity, fun a => ?_⟩
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.1 (hFcov (mem_range_self (a + |M|)))
  have hb := abs_le.1 ((hM y hy).trans (le_abs_self M))
  refine ⟨a + |M| - back y, ⟨by linarith, by linarith⟩, fun i => ?_⟩
  have h1 : dist (flow (a + |M|) i) (y i) < η :=
    (dist_le_pi_dist (flow (a + |M|)) y i).trans_lt (Metric.mem_ball.1 hdist)
  have h2 : y i = ((back y : ℝ) : AddCircle (α i)) := (congrFun (hback y hy) i).symm
  rw [h2, dist_eq_norm] at h1
  have h3 : ‖((a + |M| - back y : ℝ) : AddCircle (α i))‖ < η := by
    simpa [flow, AddCircle.coe_sub] using h1
  rw [AddCircle.norm_eq] at h3
  exact ⟨_, h3⟩

omit [Fintype ι] in
/-- After a return time `t` the interval `(t + η, t + 1 + 3 η)` meets none of the lattices. -/
theorem not_mem_lattice_of_isReturn {α : ι → ℝ} {η t : ℝ} (hη : 0 < η)
    (hα : ∀ i, 1 + 4 * η < α i) (ht : IsReturn α η t) (i : ι) (m : ℤ) :
    ¬ (t + η < m * α i ∧ m * α i < t + 1 + 3 * η) := by
  rintro ⟨h1, h2⟩
  obtain ⟨k, hk⟩ := ht i
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
  have hpos : 0 < α i := by linarith [hα i]
  have h3 : 0 < ((m - k : ℤ) : ℝ) * α i := by push_cast; linarith
  have h4 : ((m - k : ℤ) : ℝ) * α i < 1 * α i := by push_cast; linarith [hα i]
  have h5 : (0 : ℝ) < ((m - k : ℤ) : ℝ) := (mul_pos_iff_of_pos_right hpos).1 h3
  have h6 : ((m - k : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right h4 hpos.le
  have h7 : (0 : ℤ) < m - k := by exact_mod_cast h5
  have h8 : m - k < (1 : ℤ) := by exact_mod_cast h6
  omega

/-- A sequence with gaps at least one grows at least linearly. -/
theorem sub_le_of_gaps {u : ℕ → ℝ} (hgap : ∀ p, 1 ≤ u (p + 1) - u p) (k m : ℕ) :
    (m : ℝ) ≤ u (k + m) - u k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hgap (k + m)
    rw [← add_assoc]
    push_cast
    linarith

/-- **Counting lemma, block form.**  Within a bounded number `K` of steps the sequence gains a
definite amount more than `K`. -/
theorem exists_block_gain {α : ι → ℝ} (hα : ∀ i, 1 < α i) :
    ∃ (K : ℕ) (η : ℝ), 0 < K ∧ 0 < η ∧ ∀ u : ℕ → ℝ,
      (∀ p, ∃ i, ∃ m : ℤ, u p = m * α i) → (∀ p, 1 ≤ u (p + 1) - u p) →
      ∀ k, (K : ℝ) + η ≤ u (k + K) - u k := by
  classical
  obtain ⟨η, hη, hαη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ i, 1 + 4 * η < α i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min α
      exact ⟨(α i₀ - 1) / 8, by linarith [hα i₀], fun i => by linarith [hi₀ i, hα i₀]⟩
  obtain ⟨L, hL, hret⟩ := exists_return_mem_Icc α (fun i => by linarith [hα i]) hη
  obtain ⟨K, hK⟩ := exists_nat_gt (L + η + 1)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  refine ⟨K, 2 * η, hKpos, by linarith, fun u hu hgap k => ?_⟩
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hret (u k)
  -- the last index `k + j` with `u (k + j) ≤ t + η`
  have hex : ∃ j, t + η < u (k + j) := by
    refine ⟨K, ?_⟩
    have := sub_le_of_gaps hgap k K
    linarith
  have hfind := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hfind
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hj] at hfind
  have hjle : u (k + j) ≤ t + η := not_lt.1 (Nat.find_min hex (by omega))
  have hbig : t + 1 + 3 * η ≤ u (k + (j + 1)) := by
    by_contra hlt
    obtain ⟨i, m, hm⟩ := hu (k + (j + 1))
    refine not_mem_lattice_of_isReturn hη hαη ht i m ⟨?_, ?_⟩
    · rw [← hm]; exact hfind
    · rw [← hm]; exact not_le.1 hlt
  have hjK : j + 1 ≤ K := by
    have h1 := sub_le_of_gaps hgap k j
    have h2 : ((j + 1 : ℕ) : ℝ) < K := by push_cast; linarith
    exact_mod_cast h2.le
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjK
  have h1 := sub_le_of_gaps hgap k j
  have h2 := sub_le_of_gaps hgap (k + (j + 1)) r
  rw [show k + (j + 1 + r) = k + (j + 1) + r by ring]
  push_cast
  linarith

/-- **Counting lemma.**  If finitely many real numbers `α i` exceed one, then there is `δ > 0`
such that every sequence in the union of their integer multiples with consecutive gaps at least
one satisfies `(1 + δ) p ≤ u p` for all large `p`. -/
theorem exists_growth {α : ι → ℝ} (hα : ∀ i, 1 < α i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ → ℝ,
      (∀ p, ∃ i, ∃ m : ℤ, u p = m * α i) → (∀ p, 1 ≤ u (p + 1) - u p) →
      ∀ᶠ p : ℕ in atTop, (1 + δ) * p ≤ u p := by
  obtain ⟨K, η, hK, hη, hblock⟩ := exists_block_gain hα
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨η / (2 * K), by positivity, fun u hu hgap => ?_⟩
  have hb := hblock u hu hgap
  have hmul : ∀ q : ℕ, (q : ℝ) * (K + η) ≤ u (q * K) - u 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h := hb (q * K)
      rw [show (q + 1) * K = q * K + K by ring]
      push_cast
      linarith
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * K * (η - u 0) / η)
  filter_upwards [eventually_ge_atTop P] with p hp
  have hdiv : p / K * K + p % K = p := Nat.div_add_mod' p K
  have h1 := hmul (p / K)
  have h2 := sub_le_of_gaps hgap (p / K * K) (p % K)
  rw [hdiv] at h2
  have h3 : ((p / K : ℕ) : ℝ) * K + ((p % K : ℕ) : ℝ) = p := by exact_mod_cast hdiv
  have h4 : ((p % K : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.mod_lt p hK).le
  have h5 : (p : ℝ) / K - 1 ≤ ((p / K : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hKr]
    linarith
  have h6 : 2 * K * (η - u 0) / η ≤ p := hP.trans (by exact_mod_cast hp)
  rw [div_le_iff₀ hη] at h6
  have h7 : ((p : ℝ) / K - 1) * η ≤ ((p / K : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_right h5 hη.le
  have h8 : η - u 0 ≤ p * η / (2 * K) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h9 : (1 + η / (2 * K)) * p = p + p * η / (2 * K) := by ring
  have h10 : ((p : ℝ) / K - 1) * η = 2 * (p * η / (2 * K)) - η := by field_simp
  rw [h9]
  linarith

/-- **Counting contradiction** (end of the proof of Theorem 1.1).  If finitely many real numbers
`α i` exceed one, no sequence in the union of their positive integer multiples has consecutive
gaps at least one and `u p / p → 1`. -/
theorem no_sequence_of_linear_growth {α : ι → ℝ} (hα : ∀ i, 1 < α i) (u : ℕ → ℝ)
    (hu : ∀ p, 1 ≤ p → ∃ i, ∃ m : ℕ, 0 < m ∧ u p = m * α i)
    (hgap : ∀ p, 1 ≤ p → 1 ≤ u (p + 1) - u p)
    (hlim : Tendsto (fun p : ℕ => u p / p) atTop (𝓝 1)) : False := by
  obtain ⟨δ, hδ, hgrow⟩ := exists_growth hα
  have hev := hgrow (fun p => u (p + 1))
    (fun p => by
      obtain ⟨i, m, -, hm⟩ := hu (p + 1) (by omega)
      exact ⟨i, m, by simpa using hm⟩)
    (fun p => hgap (p + 1) (by omega))
  have h1 : ∀ᶠ p : ℕ in atTop, u p / p < 1 + δ / 2 := hlim.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ p : ℕ in atTop, u (p + 1) / ((p + 1 : ℕ) : ℝ) < 1 + δ / 2 :=
    (tendsto_add_atTop_nat 1).eventually h1
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * (1 + δ / 2) / δ)
  obtain ⟨p, hp1, hp2, hp3⟩ := (hev.and (h2.and (eventually_ge_atTop (P + 1)))).exists
  have hpos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hpos] at hp2
  have h3 : 2 * (1 + δ / 2) / δ ≤ p := hP.trans (by exact_mod_cast (by omega : P ≤ p))
  rw [div_le_iff₀ hδ] at h3
  push_cast at hp2
  nlinarith

end FreeBoundaryYau
