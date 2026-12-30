-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Cover
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cutoff functions near small singular sets

The capacity argument that the paper uses for the exponents `q = 1` (Lemma 4.8) and `q = 2` (Theorem
2.1, Steps 2 and 3).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace FreeBoundaryYau

private theorem cutoff_min_bound {a b c d R : ℝ}
    (ha : |a - c| ≤ R) (hb : |b - d| ≤ R) :
    |min a b - min c d| ≤ R := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

private theorem cutoff_max_zero_bound {a b R : ℝ} (h : |a - b| ≤ R) :
    |max 0 a - max 0 b| ≤ R := by
  have hR := (abs_nonneg (a - b)).trans h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

private def HasNullCutoff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : ℕ) (U : Set X) (b : ℝ≥0∞) : Prop :=
  ∃ (f g : X → ℝ),
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * dist x y) ∧
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x ∈ U, f x = 0) ∧
    μ {x | f x ≠ 1} ≤ b ∧
    Measurable g ∧
    (∀ x, ∀ᶠ y in 𝓝 x, |f y - f x| ≤ g x * dist y x) ∧
    (∫⁻ x, ENNReal.ofReal (g x) ^ q ∂μ) ≤ b

private theorem cutoff_union {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {q : ℕ} {U V : Set X} {a b : ℝ≥0∞}
    (hU : HasNullCutoff μ q U a) (hV : HasNullCutoff μ q V b) :
    HasNullCutoff μ q (U ∪ V) (a + b) := by
  obtain ⟨f, g, ⟨L, hL, hf⟩, hf₀, hfU, hμf, hg, hgf, hIg⟩ := hU
  obtain ⟨u, v, ⟨M, hM, hu⟩, hu₀, huV, hμu, hv, hvu, hIv⟩ := hV
  refine ⟨fun x => min (f x) (u x), fun x => max (g x) (v x),
    ⟨max L M, le_max_of_le_left hL, ?_⟩, ?_, ?_, ?_, hg.max hv, ?_, ?_⟩
  · intro x y
    apply cutoff_min_bound
    · exact (hf x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left L M) dist_nonneg)
    · exact (hu x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right L M) dist_nonneg)
  · intro x
    exact ⟨le_min (hf₀ x).1 (hu₀ x).1, (min_le_left _ _).trans (hf₀ x).2⟩
  · intro x hx
    change min (f x) (u x) = 0
    rcases hx with hx | hx
    · rw [hfU x hx, min_eq_left (hu₀ x).1]
    · rw [huV x hx, min_eq_right (hf₀ x).1]
  · have hsub : {x | min (f x) (u x) ≠ 1} ⊆
        {x | f x ≠ 1} ∪ {x | u x ≠ 1} := by
      intro x hx
      by_cases h : f x = 1
      · right
        intro h'
        exact hx (by simp [h, h'])
      · exact Or.inl h
    exact (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add hμf hμu))
  · intro x
    filter_upwards [hgf x, hvu x] with y hy hy'
    apply cutoff_min_bound
    · exact hy.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · exact hy'.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · have hgm : Measurable (fun x => ENNReal.ofReal (g x) ^ q) :=
      hg.ennreal_ofReal.pow_const q
    calc
      (∫⁻ x, ENNReal.ofReal (max (g x) (v x)) ^ q ∂μ) ≤
          ∫⁻ x, ENNReal.ofReal (g x) ^ q + ENNReal.ofReal (v x) ^ q ∂μ := by
            apply lintegral_mono
            intro x
            change ENNReal.ofReal (max (g x) (v x)) ^ q ≤
              ENNReal.ofReal (g x) ^ q + ENNReal.ofReal (v x) ^ q
            rcases le_total (g x) (v x) with h | h
            · rw [max_eq_right h]
              exact le_add_of_nonneg_left (by exact bot_le)
            · rw [max_eq_left h]
              exact le_add_of_nonneg_right (by exact bot_le)
      _ = (∫⁻ x, ENNReal.ofReal (g x) ^ q ∂μ) +
          (∫⁻ x, ENNReal.ofReal (v x) ^ q ∂μ) := by
            rw [lintegral_add_left hgm]
      _ ≤ a + b := add_le_add hIg hIv

private theorem cutoff_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {n q : ℕ} (hq : 1 ≤ q) (hqn : q < n)
    {C r₀ : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ x r, 0 < r → r ≤ r₀ →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ n))
    (a : X) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hr₂ : 2 * r ≤ r₀) :
    HasNullCutoff μ q (Metric.ball a r)
      (ENNReal.ofReal (C * 2 ^ n * r ^ (n - q))) := by
  let s := Metric.closedBall a (2 * r)
  let f : X → ℝ := fun x => min 1 (max 0 ((dist x a - r) / r))
  let g : X → ℝ := s.indicator (fun _ => 1 / r)
  let B : ℝ := C * (2 * r) ^ n
  let D : ℝ := C * 2 ^ n * r ^ (n - q)
  have hs : IsClosed s := Metric.isClosed_closedBall
  have hL : 0 ≤ 1 / r := by positivity
  have hD : 0 ≤ D := by
    unfold D
    positivity
  have hfac : B = D * r ^ q := by
    dsimp only [B, D]
    rw [mul_pow, mul_assoc (C * 2 ^ n) (r ^ (n - q)) (r ^ q),
      ← pow_add, Nat.sub_add_cancel hqn.le, mul_assoc]
  have hBD : B ≤ D := by
    rw [hfac]
    exact mul_le_of_le_one_right hD (pow_le_one₀ hr.le hr₁)
  have hms : μ s ≤ ENNReal.ofReal B :=
    hμ a (2 * r) (by positivity) hr₂
  have hf : ∀ x y, |f x - f y| ≤ (1 / r) * dist x y := by
    intro x y
    dsimp only [f]
    apply cutoff_min_bound
    · rw [sub_self, abs_zero]
      exact mul_nonneg hL dist_nonneg
    · apply cutoff_max_zero_bound
      have hd : |dist x a - dist y a| ≤ dist x y := by
        have h₁ := dist_triangle x y a
        have h₂ := dist_triangle y x a
        rw [dist_comm y x] at h₂
        rw [abs_le]
        constructor <;> linarith
      rw [← sub_div,
        show dist x a - r - (dist y a - r) = dist x a - dist y a by ring,
        abs_div, abs_of_pos hr,
        show 1 / r * dist x y = dist x y / r by ring]
      exact div_le_div_of_nonneg_right hd hr.le
  have hone : ∀ x ∉ s, f x = 1 := by
    intro x hx
    have hd : 2 * r < dist x a :=
      lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
    have h : 1 ≤ (dist x a - r) / r := by
      apply (le_div_iff₀ hr).mpr
      linarith
    exact min_eq_left (h.trans (le_max_right _ _))
  have hg : Measurable g := measurable_const.indicator hs.measurableSet
  refine ⟨f, g, ⟨1 / r, hL, hf⟩, ?_, ?_, ?_, hg, ?_, ?_⟩
  · intro x
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · intro x hx
    have hd := Metric.mem_ball.mp hx
    have h : (dist x a - r) / r ≤ 0 := by
      apply (div_le_iff₀ hr).mpr
      linarith
    dsimp only [f]
    rw [max_eq_left h, min_eq_right zero_le_one]
  · have hsub : {x | f x ≠ 1} ⊆ s := by
      intro x hx
      by_contra hn
      exact hx (hone x hn)
    exact (measure_mono hsub).trans
      (hms.trans (ENNReal.ofReal_le_ofReal hBD))
  · intro x
    by_cases hx : x ∈ s
    · have hgx : g x = 1 / r := Set.indicator_of_mem hx _
      rw [hgx]
      exact Eventually.of_forall fun y => hf y x
    · have hu : sᶜ ∈ 𝓝 x := hs.isOpen_compl.mem_nhds hx
      filter_upwards [hu] with y hy
      have hy' : y ∉ s := hy
      simp [g, hx, hone y hy', hone x hx]
  · have hq₀ : q ≠ 0 := Nat.ne_of_gt hq
    have heq : (fun x => ENNReal.ofReal (g x) ^ q) =
        s.indicator (fun _ => ENNReal.ofReal (1 / r) ^ q) := by
      funext x
      by_cases hx : x ∈ s
      · simp [g, hx]
      · simp [g, hx, zero_pow hq₀]
    rw [heq, lintegral_indicator hs.measurableSet, setLIntegral_const]
    calc
      ENNReal.ofReal (1 / r) ^ q * μ s ≤
          ENNReal.ofReal (1 / r) ^ q * ENNReal.ofReal B :=
        mul_le_mul_of_nonneg_left hms (by exact bot_le)
      _ = ENNReal.ofReal D := by
        rw [← ENNReal.ofReal_pow hL,
          ← ENNReal.ofReal_mul (pow_nonneg hL q)]
        congr 1
        rw [hfac, div_pow, one_pow, one_div, mul_comm D,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hr.ne'), one_mul]

private theorem cutoff_finset {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {n q : ℕ} (hq : 1 ≤ q) (hqn : q < n)
    {C r₀ : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ x r, 0 < r → r ≤ r₀ →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ n))
    (t : Finset ℕ) (ξ : ℕ → X) (r : ℕ → ℝ)
    (hr : ∀ i ∈ t, 0 < r i ∧ r i ≤ 1 ∧ 2 * r i ≤ r₀) :
    HasNullCutoff μ q (⋃ i ∈ t, Metric.ball (ξ i) (r i))
      (ENNReal.ofReal (C * 2 ^ n * ∑ i ∈ t, r i ^ (n - q))) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, mul_zero, ENNReal.ofReal_zero]
    have hq₀ : q ≠ 0 := Nat.ne_of_gt hq
    refine ⟨fun _ => 1, fun _ => 0, ⟨0, le_rfl, ?_⟩,
      ?_, ?_, ?_, measurable_const, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [zero_pow hq₀]
  | @insert i t hi ih =>
    obtain ⟨hri, hri₁, hri₂⟩ := hr i (Finset.mem_insert_self i t)
    have hrest : ∀ j ∈ t, 0 < r j ∧ r j ≤ 1 ∧ 2 * r j ≤ r₀ := by
      intro j hj
      exact hr j (Finset.mem_insert.mpr (Or.inr hj))
    have hsum : 0 ≤ ∑ j ∈ t, r j ^ (n - q) :=
      Finset.sum_nonneg fun j hj => pow_nonneg (hrest j hj).1.le _
    have hA : 0 ≤ C * 2 ^ n := by positivity
    have heq : (⋃ j ∈ insert i t, Metric.ball (ξ j) (r j)) =
        Metric.ball (ξ i) (r i) ∪ ⋃ j ∈ t, Metric.ball (ξ j) (r j) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨j, hj, hx⟩
        rcases hj with hj | hj
        · subst j
          exact Or.inl hx
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩
    rw [heq, Finset.sum_insert hi, mul_add,
      ENNReal.ofReal_add (mul_nonneg hA (pow_nonneg hri.le _)) (mul_nonneg hA hsum)]
    exact cutoff_union
      (cutoff_ball μ hq hqn hC hμ (ξ i) hri hri₁ hri₂) (ih hrest)

private theorem cutoff_limsup {X : Type*} [MetricSpace X]
    {f g : X → ℝ} (x : X)
    (h : ∀ᶠ y in 𝓝 x, |f y - f x| ≤ g x * dist y x) :
    limsup (fun y => ENNReal.ofReal |f y - f x| / edist y x) (𝓝[≠] x) ≤
      ENNReal.ofReal (g x) := by
  change sInf {b : ℝ≥0∞ | ∀ᶠ y in 𝓝[≠] x,
    ENNReal.ofReal |f y - f x| / edist y x ≤ b} ≤ ENNReal.ofReal (g x)
  apply sInf_le
  change ∀ᶠ y in 𝓝[≠] x,
    ENNReal.ofReal |f y - f x| / edist y x ≤ ENNReal.ofReal (g x)
  have hev : ∀ᶠ y in 𝓝[≠] x, |f y - f x| ≤ g x * dist y x :=
    h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with y hy hne
  have hp : 0 < dist y x := dist_pos.mpr (show y ≠ x from hne)
  rw [edist_dist, ← ENNReal.ofReal_div_of_pos hp]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mpr hy)

/-- **Cutoff functions near a small set.**  Let `1 ≤ q < n`.  Let `μ` be a measure with `μ (B_r(x)) ≤ C r ^ n` for
the balls of radius at most `r₀`, and let `K` be a compact set with vanishing Hausdorff measure of
dimension `n - q`.  Then for every `ε > 0` there is a Lipschitz function `φ` with values in `[0, 1]`
that vanishes near `K` and equals one outside a set of measure less than `ε`, and a function `G` that
bounds its local Lipschitz constants with `∫ G ^ q dμ < ε`. -/
theorem exists_cutoff_of_null {X : Type*} [Nonempty X] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {n q : ℕ} (hq : 1 ≤ q) (hqn : q < n) {C r₀ : ℝ} (hC : 0 ≤ C)
    (hr₀ : 0 < r₀)
    (hμ : ∀ x r, 0 < r → r ≤ r₀ → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ n)) {K : Set X}
    (hK : IsCompact K) (hnull : μH[((n - q : ℕ) : ℝ)] K = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : X → ℝ) (G : X → ℝ≥0∞), (∃ L, LipschitzWith L φ) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, φ x = 0) ∧ μ {x | φ x ≠ 1} < ENNReal.ofReal ε ∧
      Measurable G ∧
      (∀ x, limsup (fun y => ENNReal.ofReal |φ y - φ x| / edist y x) (𝓝[≠] x) ≤ G x) ∧
      ∫⁻ x, G x ^ q ∂μ < ENNReal.ofReal ε := by
  let a : ℝ := min (r₀ / 4) 1
  let A : ℝ := C * 2 ^ n
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hAp : 0 < A + 1 := by positivity
  let δ : ℝ := min (a ^ (n - q)) (ε / (A + 1))
  have hδ : 0 < δ := lt_min (pow_pos ha _) (div_pos hε hAp)
  obtain ⟨t, ξ, r, ht, hcover, hsum⟩ :=
    exists_finite_cover hK (d := n - q)
      (Nat.ne_of_gt (Nat.sub_pos_of_lt hqn)) hnull hδ
  have hnonneg : 0 ≤ ∑ i ∈ t, r i ^ (n - q) :=
    Finset.sum_nonneg fun i hi => pow_nonneg (ht i hi).2.le _
  have hr : ∀ i ∈ t, 0 < r i ∧ r i ≤ 1 ∧ 2 * r i ≤ r₀ := by
    intro i hi
    have hsingle : r i ^ (n - q) ≤ ∑ j ∈ t, r j ^ (n - q) :=
      Finset.single_le_sum (f := fun j => r j ^ (n - q))
        (fun j hj => pow_nonneg (ht j hj).2.le _) hi
    have hsmall : r i ^ (n - q) < a ^ (n - q) :=
      hsingle.trans_lt (hsum.trans_le (min_le_left _ _))
    have hri : r i ≤ a := by
      by_contra! h
      exact (not_le_of_gt hsmall) (pow_le_pow_left₀ ha.le h.le (n - q))
    have hri₀ : r i ≤ r₀ / 4 := hri.trans (min_le_left _ _)
    exact ⟨(ht i hi).2, hri.trans (min_le_right _ _), by linarith⟩
  have hbudget :
      ENNReal.ofReal (C * 2 ^ n * ∑ i ∈ t, r i ^ (n - q)) < ENNReal.ofReal ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
    have hlt : (∑ i ∈ t, r i ^ (n - q)) * (A + 1) < ε :=
      (lt_div_iff₀ hAp).mp (hsum.trans_le (min_le_right _ _))
    change A * (∑ i ∈ t, r i ^ (n - q)) < ε
    nlinarith
  obtain ⟨φ, g, ⟨L, hL, hlip⟩, hφ, hzero, hmeasure, hg, hloc, hint⟩ :=
    cutoff_finset μ hq hqn hC hμ t ξ r hr
  refine ⟨φ, fun x => ENNReal.ofReal (g x), ?_, hφ,
    ⟨⋃ i ∈ t, Metric.ball (ξ i) (r i), ?_, hcover, hzero⟩,
    hmeasure.trans_lt hbudget, hg.ennreal_ofReal, ?_, hint.trans_lt hbudget⟩
  · refine ⟨⟨L, hL⟩, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    rw [Real.dist_eq]
    exact hlip x y
  · exact isOpen_iUnion fun i => isOpen_iUnion fun _ => Metric.isOpen_ball
  · intro x
    exact cutoff_limsup x (hloc x)

end FreeBoundaryYau
