-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Subsequences that are good on all small annuli, or at all but finitely many points

The extraction steps in the proofs of Lemma 4.3, of Lemma 4.4 (Step 0) and of Theorem 4.5.  The
property `Good` stands for the almost-minimizing property of the `j`-th slice.
-/

@[expose] public section

open Filter

namespace FreeBoundaryYau

private theorem unbounded_failure {P : ℕ → Prop}
    (h : ¬ (∀ᶠ k in atTop, P k)) (m : ℕ) :
    ∃ k, m ≤ k ∧ ¬ P k := by
  classical
  by_contra hn
  apply h
  refine eventually_atTop.2 ⟨m, ?_⟩
  intro k hk
  by_contra hP
  exact hn ⟨k, hk, hP⟩

private theorem extract_indices (P : ℕ → ℕ → Prop)
    (h : ∀ n m, ∃ k, m ≤ k ∧ P n k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P n (φ n) := by
  classical
  let f (n m : ℕ) : ℕ := Classical.choose (h n m)
  have hf (n m : ℕ) : m ≤ f n m ∧ P n (f n m) :=
    Classical.choose_spec (h n m)
  let φ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0)
    (fun n k => f (n + 1) (k + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    exact (hf (n + 1) (φ n + 1)).1
  · intro n
    cases n with
    | zero => exact (hf 0 0).2
    | succ n => exact (hf (n + 1) (φ n + 1)).2

/-- Let `C ≥ 1`.  Suppose that for every family of `K` intervals `(a i, b i)` in `(0, r)` with `C b_{i'} < a_i` for
`i < i'`, and for all large `j`, at least one interval is good for `j`.  Then a subsequence and a
radius `r₀` exist such that every interval in `(0, r₀)` is good for all large members of the
subsequence. -/
theorem exists_good_subsequence {K : ℕ} {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C)
    {Good : ℕ → ℝ → ℝ → Prop}
    (h : ∀ a b : Fin K → ℝ, (∀ i, 0 < a i ∧ a i < b i ∧ b i < r) →
      (∀ i i', i < i' → C * b i' < a i) → ∀ᶠ j in atTop, ∃ i, Good j (a i) (b i)) :
    ∃ (r₀ : ℝ) (φ : ℕ → ℕ), 0 < r₀ ∧ r₀ ≤ r ∧ StrictMono φ ∧
      ∀ a b, 0 < a → a < b → b < r₀ → ∀ᶠ k in atTop, Good (φ k) a b := by
  classical
  by_contra hno
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have aux : ∀ q : ℕ, ∃ (a b : ℕ → ℝ) (t : ℝ) (φ : ℕ → ℕ),
      0 < t ∧ t ≤ r ∧ StrictMono φ ∧
      (∀ i < q, 0 < a i ∧ a i < b i ∧ b i < r ∧ C * t ≤ a i) ∧
      (∀ i j : ℕ, i < j → j < q → C * b j < a i) ∧
      (∀ n : ℕ, ∀ i < q, ¬ Good (φ n) (a i) (b i)) := by
    intro q
    induction q with
    | zero =>
      refine ⟨fun _ => 0, fun _ => 0, r, id, hr, le_rfl, strictMono_id,
        ?_, ?_, ?_⟩
      · intro i hi
        exact (Nat.not_lt_zero i hi).elim
      · intro i j _ hj
        exact (Nat.not_lt_zero j hj).elim
      · intro n i hi
        exact (Nat.not_lt_zero i hi).elim
    | succ q ih =>
      obtain ⟨a, b, t, φ, ht, htr, hφ, hI, hsep, hbad⟩ := ih
      have hfail : ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < t ∧
          ¬ (∀ᶠ k in atTop, Good (φ k) u v) := by
        by_contra hn
        apply hno
        refine ⟨t, φ, ht, htr, hφ, ?_⟩
        intro u v hu huv hvt
        by_contra hg
        exact hn ⟨u, v, hu, huv, hvt, hg⟩
      obtain ⟨u, v, hu, huv, hvt, hfail⟩ := hfail
      obtain ⟨ψ, hψ, hψbad⟩ :=
        extract_indices (fun _ k => ¬ Good (φ k) u v)
          (fun _ => unbounded_failure hfail)
      have hsub : u / C ≤ t :=
        (div_le_self hu.le hC).trans (huv.trans hvt).le
      have hscale : C * (u / C) = u := by
        rw [mul_comm, div_mul_cancel₀ _ hCp.ne']
      refine ⟨(fun i => if i < q then a i else u),
        (fun i => if i < q then b i else v), u / C, φ ∘ ψ,
        div_pos hu hCp, hsub.trans htr, hφ.comp hψ, ?_, ?_, ?_⟩
      · intro i _
        by_cases hi : i < q
        · simp only [if_pos hi]
          obtain ⟨hai, hab, hbi, hti⟩ := hI i hi
          exact ⟨hai, hab, hbi, (mul_le_mul_of_nonneg_left hsub hCp.le).trans hti⟩
        · simp only [if_neg hi]
          exact ⟨hu, huv, hvt.trans_le htr, hscale.le⟩
      · intro i j hij hj
        have hi : i < q := lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)
        by_cases hjq : j < q
        · simp only [if_pos hi, if_pos hjq]
          exact hsep i j hij hjq
        · simp only [if_pos hi, if_neg hjq]
          exact (mul_lt_mul_of_pos_left hvt hCp).trans_le (hI i hi).2.2.2
      · intro n i _
        by_cases hi : i < q
        · simp only [Function.comp_apply, if_pos hi]
          exact hbad (ψ n) i hi
        · simp only [Function.comp_apply, if_neg hi]
          exact hψbad n
  obtain ⟨a, b, t, φ, _, _, hφ, hI, hsep, hbad⟩ := aux K
  have hg := h (fun i => a i.val) (fun i => b i.val)
    (fun i => ⟨(hI i.val i.isLt).1, (hI i.val i.isLt).2.1,
      (hI i.val i.isLt).2.2.1⟩)
    (fun i j hij => hsep i.val j.val hij j.isLt)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hg
  obtain ⟨i, hi⟩ := hm (φ m) (hφ.id_le m)
  exact hbad m i.val i.isLt hi

/-- Let `ρ k x` be the good radius of the `k`-th slice at the point `x`.  Suppose that for any `N`
distinct points a positive number bounds from below the good radius at one of them, for all large
`k`.  Then along a subsequence the good radii stay away from zero at all points outside a set with
fewer than `N` elements. -/
theorem exists_finite_exceptional_set {X : Type*} {N : ℕ} {ρ : ℕ → X → ℝ}
    (h : ∀ x : Fin N → X, Function.Injective x →
      ∃ s, 0 < s ∧ ∀ᶠ k in atTop, ∃ i, s ≤ ρ k (x i)) :
    ∃ (φ : ℕ → ℕ) (E : Finset X), StrictMono φ ∧ E.card < N ∧
      ∀ x ∉ E, ∃ s, 0 < s ∧ ∀ᶠ k in atTop, s ≤ ρ (φ k) x := by
  classical
  by_contra hno
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hden (n : ℕ) : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hδpos (n : ℕ) : 0 < δ n :=
    div_pos zero_lt_one (hden n)
  have hδmono : Antitone δ := by
    intro i j hij
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 :=
      add_le_add (Nat.cast_le.mpr hij) le_rfl
    exact one_div_le_one_div_of_le (hden i) hij'
  have hsmall (s : ℝ) (hs : 0 < s) : ∃ n : ℕ, δ n < s := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
    refine ⟨n, ?_⟩
    have hlt : 1 / s < (n : ℝ) + 1 :=
      hn.trans (lt_add_of_pos_right _ zero_lt_one)
    change 1 / ((n : ℝ) + 1) < s
    apply (div_lt_iff₀ (hden n)).2
    rw [mul_comm s]
    exact (div_lt_iff₀ hs).1 hlt
  have aux : ∀ q : ℕ, q ≤ N →
      ∃ (φ : ℕ → ℕ) (E : Finset X), StrictMono φ ∧ E.card = q ∧
        ∀ k : ℕ, ∀ x ∈ E, ρ (φ k) x < δ k := by
    intro q
    induction q with
    | zero =>
      intro _
      refine ⟨id, ∅, strictMono_id, Finset.card_empty, ?_⟩
      intro k x hx
      exact (Finset.notMem_empty x hx).elim
    | succ q ih =>
      intro hq
      have hqN : q < N := hq
      obtain ⟨φ, E, hφ, hcard, hE⟩ := ih hqN.le
      have hfail : ∃ x : X, x ∉ E ∧
          ∀ s : ℝ, 0 < s → ¬ (∀ᶠ k in atTop, s ≤ ρ (φ k) x) := by
        by_contra hn
        apply hno
        refine ⟨φ, E, hφ, ?_, ?_⟩
        · rw [hcard]
          exact hqN
        · intro x hx
          by_contra hx'
          apply hn
          refine ⟨x, hx, ?_⟩
          intro s hs he
          exact hx' ⟨s, hs, he⟩
      obtain ⟨x, hx, hfail⟩ := hfail
      obtain ⟨ψ, hψ, hψbad⟩ :=
        extract_indices (fun n k => ¬ δ n ≤ ρ (φ k) x)
          (fun n => unbounded_failure (hfail (δ n) (hδpos n)))
      refine ⟨φ ∘ ψ, insert x E, hφ.comp hψ, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hx, hcard]
      · intro k y hy
        rcases Finset.mem_insert.mp hy with hyx | hyE
        · subst y
          exact lt_of_not_ge (hψbad k)
        · exact (hE (ψ k) y hyE).trans_le (hδmono (hψ.id_le k))
  obtain ⟨φ, E, hφ, hcard, hE⟩ := aux N le_rfl
  have hcard' : Fintype.card ↥E = N := by
    rw [Fintype.card_coe, hcard]
  let e : ↥E ≃ Fin N := Fintype.equivFinOfCardEq hcard'
  obtain ⟨s, hs, hg⟩ := h (fun i => (e.symm i).val) (by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij))
  obtain ⟨m, hm⟩ := eventually_atTop.1 hg
  obtain ⟨n, hn⟩ := hsmall s hs
  let k := max m n
  have hmk : m ≤ φ k :=
    (le_max_left m n).trans (hφ.id_le k)
  have hks : δ k < s :=
    lt_of_le_of_lt (hδmono (le_max_right m n)) hn
  obtain ⟨i, hi⟩ := hm (φ k) hmk
  exact (not_lt_of_ge hi) ((hE k (e.symm i).val (e.symm i).property).trans hks)

end FreeBoundaryYau
