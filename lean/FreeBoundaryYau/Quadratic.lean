-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# The squared distance to a point near the origin of good coordinates
-/

@[expose] public section

open Filter Topology

namespace FreeBoundaryYau

private lemma continuousAt_finite_sum {Z : Type*} [TopologicalSpace Z] {z : Z}
    {ι : Type*} [Fintype ι] {f : Z → ι → ℝ}
    (h : ∀ i, ContinuousAt (fun t => f t i) z) :
    ContinuousAt (fun t => ∑ i, f t i) z := by
  classical
  have aux (s : Finset ι) : ContinuousAt (fun t => ∑ i ∈ s, f t i) z := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact aux Finset.univ

private lemma continuousAt_pullback {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {x : X} {z : Z}
    {f : X → ℝ} {g : Z → X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g z) (hx : g z = x) :
    ContinuousAt (fun t => f (g t)) z := by
  subst x
  exact Filter.Tendsto.comp hf.tendsto hg.tendsto

private lemma isCompact_sum_sq_one {ι : Type*} [Fintype ι] :
    IsCompact {v : ι → ℝ | ∑ i, v i ^ 2 = 1} := by
  have hc : Continuous (fun v : ι → ℝ => ∑ i, v i ^ 2) := by
    fun_prop
  have hclosed : IsClosed {v : ι → ℝ | ∑ i, v i ^ 2 = 1} :=
    isClosed_eq hc continuous_const
  have hbox : IsCompact (Set.Icc (fun _ : ι => (-1 : ℝ)) (fun _ => 1)) :=
    isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro v hv
  change ∑ i, v i ^ 2 = 1 at hv
  have hb (i : ι) : v i ^ 2 ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun j => v j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  constructor
  · intro i
    change -1 ≤ v i
    nlinarith [hb i, sq_nonneg (v i + 1)]
  · intro i
    change v i ≤ 1
    nlinarith [hb i, sq_nonneg (v i - 1)]

private lemma extend_quadratic_bound {ι : Type*} [Fintype ι]
    (M : ι → ι → ℝ) (C : ℝ)
    (hb : ∀ v : ι → ℝ, ∑ i, v i ^ 2 = 1 →
      ∑ j, (∑ i, 2 * v i * M i j) ^ 2 ≤ C)
    (w : ι → ℝ) :
    ∑ j, (∑ i, 2 * w i * M i j) ^ 2 ≤ C * ∑ i, w i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i, w i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hw (i : ι) : w i = 0 := by
      have hle : w i ^ 2 ≤ ∑ j, w j ^ 2 :=
        Finset.single_le_sum (f := fun j => w j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have he : w i ^ 2 = 0 :=
        le_antisymm (hle.trans hzero.ge) (sq_nonneg _)
      rw [pow_two] at he
      exact (mul_eq_zero.mp he).elim id id
    simp [hw]
  · let s := Real.sqrt (∑ i, w i ^ 2)
    have hs : s ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt hnonneg
    have hu : ∑ i, (w i / s) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div, hs, div_self hpos.ne']
    have h := hb (fun i => w i / s) hu
    have hj (j : ι) :
        (∑ i, 2 * (w i / s) * M i j) = (∑ i, 2 * w i * M i j) / s := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [hj, div_pow, ← Finset.sum_div, hs] at h
    exact (div_le_iff₀ hpos).mp h

set_option maxHeartbeats 800000 in
/-- Let `J y` be a matrix that depends continuously on `y` at `x` and is the identity at `x`, and let
`H y` be continuous at `x`.  For `y` near `x` and small vectors `w` the matrix
`∑ i, (2 J_i ⊗ J_i + 2 w_i H_i)` has trace at least `2 n - 1` over every hyperplane, and the vector
`∑ i, 2 w_i J_i` has squared length at most `(4 + 4 / n) |w|²`. -/
theorem exists_quadratic_bounds {Y : Type*} [TopologicalSpace Y] {n : ℕ} (hn : 0 < n) {x : Y}
    {J : Y → Fin (n + 1) → Fin (n + 1) → ℝ} {H : Y → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hJ : ∀ i j, ContinuousAt (fun y => J y i j) x)
    (hH : ∀ i j k, ContinuousAt (fun y => H y i j k) x)
    (hJx : ∀ i j, J x i j = if i = j then 1 else 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ y in 𝓝 x, ∀ w : Fin (n + 1) → ℝ, (∀ i, |w i| < ρ) →
      (∀ ν : Fin (n + 1) → ℝ, ∑ i, ν i ^ 2 = 1 →
        2 * (n : ℝ) - 1 ≤ ∑ j, ∑ i, (2 * (J y i j * J y i j) + 2 * w i * H y i j j)
          - ∑ j, ∑ k, ν j * ν k * ∑ i, (2 * (J y i j * J y i k) + 2 * w i * H y i j k)) ∧
      ∑ j, (∑ i, 2 * w i * J y i j) ^ 2 ≤ (4 + 4 / (n : ℝ)) * ∑ i, w i ^ 2 := by
  let V := Fin (n + 1) → ℝ
  let K : Set V := {v | ∑ i, v i ^ 2 = 1}
  have hK : IsCompact K := isCompact_sum_sq_one
  let A (p : Y × V) (j k : Fin (n + 1)) : ℝ :=
    ∑ i, (2 * (J p.1 i j * J p.1 i k) + 2 * p.2 i * H p.1 i j k)
  let F (p : Y × V) (v : V) : ℝ :=
    (∑ j, A p j j) - ∑ j, ∑ k, v j * v k * A p j k
  have hA0 (j k : Fin (n + 1)) :
      A (x, 0) j k = if j = k then 2 else 0 := by
    change (∑ i, (2 * (J x i j * J x i k) + 2 * (0 : ℝ) * H x i j k)) =
      if j = k then 2 else 0
    simp only [mul_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single j]
    · by_cases h : j = k <;> simp [hJx, h]
    · intro i _ hij
      simp [hJx, hij]
    · simp
  have hF0 (v : V) (hv : ∑ i, v i ^ 2 = 1) :
      F (x, 0) v = 2 * (n : ℝ) := by
    have ht : (∑ j, A (x, 0) j j) = ((n : ℝ) + 1) * 2 := by
      simp [hA0, nsmul_eq_mul]
    have hrow (j : Fin (n + 1)) :
        (∑ k, v j * v k * A (x, 0) j k) = v j ^ 2 * 2 := by
      rw [Finset.sum_eq_single j]
      · simp [hA0, pow_two]
      · intro k _ hkj
        simp [hA0, Ne.symm hkj]
      · simp
    unfold F
    rw [ht]
    simp only [hrow, ← Finset.sum_mul, hv]
    ring
  have hFc (v : V) :
      ContinuousAt (fun z : (Y × V) × V => F z.1 z.2) ((x, 0), v) := by
    have hp : ContinuousAt (fun z : (Y × V) × V => z.1.1) ((x, 0), v) := by
      fun_prop
    have hw (i : Fin (n + 1)) :
        ContinuousAt (fun z : (Y × V) × V => z.1.2 i) ((x, 0), v) := by
      fun_prop
    have hv (i : Fin (n + 1)) :
        ContinuousAt (fun z : (Y × V) × V => z.2 i) ((x, 0), v) := by
      fun_prop
    have htwo :
        ContinuousAt (fun _ : (Y × V) × V => (2 : ℝ)) ((x, 0), v) :=
      continuousAt_const
    have hj (i j : Fin (n + 1)) :
        ContinuousAt (fun z : (Y × V) × V => J z.1.1 i j) ((x, 0), v) :=
      continuousAt_pullback (f := fun y => J y i j)
        (g := fun z : (Y × V) × V => z.1.1) (hJ i j) hp rfl
    have hh (i j k : Fin (n + 1)) :
        ContinuousAt (fun z : (Y × V) × V => H z.1.1 i j k) ((x, 0), v) :=
      continuousAt_pullback (f := fun y => H y i j k)
        (g := fun z : (Y × V) × V => z.1.1) (hH i j k) hp rfl
    have ha (j k : Fin (n + 1)) :
        ContinuousAt (fun z : (Y × V) × V => A z.1 j k) ((x, 0), v) := by
      dsimp only [A]
      apply continuousAt_finite_sum
      intro i
      exact (htwo.mul ((hj i j).mul (hj i k))).add
        ((htwo.mul (hw i)).mul (hh i j k))
    dsimp only [F]
    apply ContinuousAt.sub
    · apply continuousAt_finite_sum
      intro j
      exact ha j j
    · apply continuousAt_finite_sum
      intro j
      apply continuousAt_finite_sum
      intro k
      exact ((hv j).mul (hv k)).mul (ha j k)
  have hnearF : ∀ᶠ p in 𝓝 (x, (0 : V)),
      ∀ v ∈ K, 2 * (n : ℝ) - 1 ≤ F p v := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have hlt : 2 * (n : ℝ) - 1 < F (x, 0) v := by
      rw [hF0 v hv]
      linarith
    have he : ∀ᶠ r : ℝ in 𝓝 (F (x, 0) v), 2 * (n : ℝ) - 1 ≤ r :=
      Ici_mem_nhds hlt
    exact (hFc v).tendsto.eventually he
  let E (y : Y) (v : V) : ℝ :=
    ∑ j, (∑ i, 2 * v i * J y i j) ^ 2
  have hE0 (v : V) (hv : ∑ i, v i ^ 2 = 1) : E x v = 4 := by
    have hcol (j : Fin (n + 1)) :
        (∑ i, 2 * v i * J x i j) ^ 2 = 4 * v j ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp only [hJx, if_true, mul_one]
        ring
      · intro i _ hij
        simp [hJx, hij]
      · simp
    unfold E
    simp only [hcol, ← Finset.mul_sum, hv, mul_one]
  have hEc (v : V) :
      ContinuousAt (fun z : Y × V => E z.1 z.2) (x, v) := by
    have hp : ContinuousAt (fun z : Y × V => z.1) (x, v) := by
      fun_prop
    have hw (i : Fin (n + 1)) :
        ContinuousAt (fun z : Y × V => z.2 i) (x, v) := by
      fun_prop
    have htwo : ContinuousAt (fun _ : Y × V => (2 : ℝ)) (x, v) :=
      continuousAt_const
    have hj (i j : Fin (n + 1)) :
        ContinuousAt (fun z : Y × V => J z.1 i j) (x, v) :=
      continuousAt_pullback (f := fun y => J y i j)
        (g := fun z : Y × V => z.1) (hJ i j) hp rfl
    have hinner (j : Fin (n + 1)) :
        ContinuousAt (fun z : Y × V => ∑ i, 2 * z.2 i * J z.1 i j) (x, v) := by
      apply continuousAt_finite_sum
      intro i
      exact (htwo.mul (hw i)).mul (hj i j)
    dsimp only [E]
    apply continuousAt_finite_sum
    intro j
    exact (hinner j).pow 2
  have hnearE : ∀ᶠ y in 𝓝 x, ∀ v ∈ K, E y v ≤ 4 + 4 / (n : ℝ) := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlt : E x v < 4 + 4 / (n : ℝ) := by
      rw [hE0 v hv]
      exact lt_add_of_pos_right _ (div_pos (by norm_num) hn')
    have he : ∀ᶠ r : ℝ in 𝓝 (E x v), r ≤ 4 + 4 / (n : ℝ) :=
      Iic_mem_nhds hlt
    exact (hEc v).tendsto.eventually he
  rw [nhds_prod_eq] at hnearF
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hnearF
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hs, hnearE] with y hy hEy
  intro w hw
  have hwt : w ∈ t := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    apply (pi_norm_lt_iff hρ).2
    intro i
    simpa only [Real.norm_eq_abs] using hw i
  have hmem : (y, w) ∈ s ×ˢ t := ⟨hy, hwt⟩
  have hfirst : ∀ v ∈ K, 2 * (n : ℝ) - 1 ≤ F (y, w) v :=
    hst hmem
  constructor
  · change ∀ v ∈ K, 2 * (n : ℝ) - 1 ≤ F (y, w) v
    exact hfirst
  · exact extend_quadratic_bound (J y) (4 + 4 / (n : ℝ)) hEy w

end FreeBoundaryYau
