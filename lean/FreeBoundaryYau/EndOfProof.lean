-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Sequences

/-!
# The end of the proof of Theorem 1.1

From the numerical output of Proposition 2.9, Theorem 3.1, Lemma 5.1, Proposition 5.2 and
Theorem 4.5 the contradiction follows: a common subsequence of the parameters, the single wall in
each limit width, and the counting lemma.
-/

@[expose] public section

open Filter Topology Set

namespace FreeBoundaryYau

/-- A common subsequence along which `A k` and every `b k p` converge. -/
theorem exists_common_subseq {A : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {l r : ℝ} {R : ℕ → ℝ}
    (hA : ∀ k, A k ∈ Icc l r) (hb : ∀ k p, b k p ∈ Icc 0 (R p)) :
    ∃ (φ : ℕ → ℕ) (Alim : ℝ) (w : ℕ → ℝ), StrictMono φ ∧
      Tendsto (fun k => A (φ k)) atTop (𝓝 Alim) ∧
      ∀ p, Tendsto (fun k => b (φ k) p) atTop (𝓝 (w p)) := by
  have hcomp : IsCompact (Icc l r ×ˢ (univ.pi fun p => Icc 0 (R p)) : Set (ℝ × (ℕ → ℝ))) :=
    isCompact_Icc.prod (isCompact_univ_pi fun p => isCompact_Icc)
  obtain ⟨z, -, φ, hφ, hz⟩ := hcomp.tendsto_subseq (x := fun k => (A k, b k))
    fun k => ⟨hA k, fun p _ => hb k p⟩
  exact ⟨φ, z.1, z.2, hφ, (continuous_fst.tendsto z).comp hz, fun p =>
    ((continuous_apply p).tendsto _).comp ((continuous_snd.tendsto z).comp hz)⟩

/-- **End of the proof of Theorem 1.1.**  Let `n ≥ 1`.  `S i` are the finitely many interior walls of the core,
`area i` their areas and `d i ∈ {1, 2}` their sidedness factors.  `A k` and `b k p` are the numbers
`A_c` and `b_p(c)` along a sequence of admissible parameters `c`, with `b k 0 = 0`.  The other hypotheses
are the pairwise intersection and the area bound of Proposition 2.9, the bounds of Lemma 5.1, the two
estimates of Proposition 5.2, and the realization of positive limits by sums of areas of disjoint walls in
Theorem 4.5 with Lemma 2.3.  They contradict each other. -/
theorem no_finite_core {X ι : Type*} [Fintype ι] (S : ι → Set X) (area : ι → ℝ) (d : ι → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {A₀ ε₀ a₀ C : ℝ} (hε₀ : 0 < ε₀) (ha₀ : 0 < a₀)
    (hmeet : ∀ i j, (S i ∩ S j).Nonempty)
    (harea : ∀ i, A₀ + 4 * ε₀ < d i * area i)
    (A : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (hb0 : ∀ k, b k 0 = 0)
    (hA : ∀ k, a₀ ≤ A k ∧ A k ≤ A₀ + ε₀)
    (hlow : ∀ k p, A k ≤ b k (p + 1) - b k p)
    (hupp : ∀ k p, 1 ≤ p → b k p ≤ p * A k + C * (p : ℝ) ^ (1 / ((n : ℝ) + 1)))
    (hreal : ∀ (φ : ℕ → ℕ) (p : ℕ) (w : ℝ), StrictMono φ → 1 ≤ p →
      Tendsto (fun k => b (φ k) p) atTop (𝓝 w) → 0 < w →
      ∃ m : ι → ℕ, w = ∑ i, (m i : ℝ) * area i ∧ (∀ i, d i ∣ m i) ∧
        ∀ i j, i ≠ j → m i ≠ 0 → m j ≠ 0 → Disjoint (S i) (S j)) : False := by
  classical
  have hbnonneg : ∀ k p, 0 ≤ b k p := by
    intro k p
    induction p with
    | zero => rw [hb0]
    | succ p ih => linarith [hlow k p, (hA k).1]
  -- the common subsequence
  obtain ⟨φ, Alim, w, hφ, hAlim, hw⟩ := exists_common_subseq (A := A) (b := b)
    (l := a₀) (r := A₀ + ε₀)
    (R := fun p => p * (A₀ + ε₀) + |C| * (p : ℝ) ^ (1 / ((n : ℝ) + 1))) (fun k => hA k) (by
      intro k p
      refine ⟨hbnonneg k p, ?_⟩
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [hb0]
        have h0 : 0 ≤ A₀ + ε₀ := ha₀.le.trans ((hA k).1.trans (hA k).2)
        positivity
      · refine (hupp k p hp).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (hA k).2 (by positivity)
        · exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hA1 : a₀ ≤ Alim := ge_of_tendsto' hAlim fun k => (hA _).1
  have hA2 : Alim ≤ A₀ + ε₀ := le_of_tendsto' hAlim fun k => (hA _).2
  have hApos : 0 < Alim := ha₀.trans_le hA1
  have hw0 : w 0 = 0 := tendsto_nhds_unique (hw 0) (by simp [hb0])
  have hwlow : ∀ p, Alim ≤ w (p + 1) - w p := fun p =>
    le_of_tendsto_of_tendsto' hAlim ((hw (p + 1)).sub (hw p)) fun k => hlow _ p
  have hwupp : ∀ p, 1 ≤ p → w p ≤ p * Alim + C * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := fun p hp =>
    le_of_tendsto_of_tendsto' (hw p) ((hAlim.const_mul _).add_const _) fun k => hupp _ p hp
  have hwlin : ∀ p : ℕ, p * Alim ≤ w p := by
    intro p
    induction p with
    | zero => simp [hw0]
    | succ p ih => push_cast; linarith [hwlow p]
  -- each limit width is a multiple of one wall
  have hone : ∀ p, 1 ≤ p → ∃ i, ∃ m : ℕ, 0 < m ∧ w p = m * (d i * area i) := by
    intro p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hwpos : 0 < w p := (mul_pos hp' hApos).trans_le (hwlin p)
    obtain ⟨m, hm, hdvd, hdisj⟩ := hreal φ p (w p) hφ hp (hw p) hwpos
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [hm] at hwpos
      simp [hcon] at hwpos
    have hother : ∀ j, j ≠ i → m j = 0 := by
      intro j hji
      by_contra hj
      exact (hmeet j i).ne_empty (hdisj j i hji hj hi).inter_eq
    obtain ⟨q, hq⟩ := hdvd i
    refine ⟨i, q, Nat.pos_of_ne_zero fun h0 => hi (by rw [hq, h0, mul_zero]), ?_⟩
    rw [hm, Finset.sum_eq_single i (fun j _ hj => by simp [hother j hj]) (by simp), hq]
    push_cast
    ring
  -- the counting lemma for `w p / Alim`
  refine no_sequence_of_linear_growth (α := fun i => d i * area i / Alim)
    (fun i => (one_lt_div hApos).2 (by linarith [harea i])) (fun p => w p / Alim) ?_ ?_ ?_
  · intro p hp
    obtain ⟨i, m, hmpos, hm⟩ := hone p hp
    exact ⟨i, m, hmpos, by simp only [hm]; ring⟩
  · intro p _
    rw [← sub_div]
    exact (one_le_div hApos).2 (hwlow p)
  · have hθ : 0 < 1 - 1 / ((n : ℝ) + 1) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    have hdecay : Tendsto (fun p : ℕ => 1 + C / Alim * (p : ℝ) ^ (-(1 - 1 / ((n : ℝ) + 1))))
        atTop (𝓝 1) := by
      have h1 := ((tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop).const_mul (C / Alim)
      simpa using h1.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with p hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      rw [div_div, one_le_div (by positivity)]
      linarith [hwlin p]
    · filter_upwards [eventually_ge_atTop 1] with p hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have h2 : (p : ℝ) ^ (-(1 - 1 / ((n : ℝ) + 1))) = (p : ℝ) ^ (1 / ((n : ℝ) + 1)) / p := by
        rw [neg_sub, Real.rpow_sub hp', Real.rpow_one]
      rw [h2, div_div, div_le_iff₀ (by positivity)]
      calc w p ≤ p * Alim + C * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := hwupp p hp
        _ = (1 + C / Alim * ((p : ℝ) ^ (1 / ((n : ℝ) + 1)) / p)) * (Alim * p) := by
          field_simp

end FreeBoundaryYau
