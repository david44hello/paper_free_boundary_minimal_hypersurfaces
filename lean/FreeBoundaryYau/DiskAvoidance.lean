-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A disk can be moved off the singular set

Step 1 of the proof of Theorem 2.1 and the proof of Lemma 2.4: a small translation of the inner part of
a disk avoids a set of `(n - 1)`-dimensional measure zero in a space of dimension `n + 1`.
-/

@[expose] public section

open Set MeasureTheory Metric Filter
open scoped MeasureTheory ContDiff Topology

namespace FreeBoundaryYau

private lemma term_lt_of_iSup_lt {ι : Sort*} {a : ι → ENNReal} {b : ENNReal}
    (h : (⨆ i, a i) < b) (i : ι) : a i < b :=
  (le_iSup a i).trans_lt h

open MeasureTheory.Measure in
private lemma exists_small_diameter_cover {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {A : Set X}
    (hA : μH[(k : ℝ)] A = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Set X),
      A ⊆ ⋃ i, U i ∧ (∀ i, ediam (U i) < 1) ∧
        (∑' i, ediam (U i) ^ k) ≤ ENNReal.ofReal ε := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [Nat.cast_zero] at hA
    rcases A.eq_empty_or_nonempty with he | hne
    · refine ⟨Empty, inferInstance, fun _ => ∅, ?_, ?_, ?_⟩
      · simp [he]
      · intro i
        exact nomatch i
      · simp
    · have h := one_le_hausdorffMeasure_zero_of_nonempty hne
      rw [hA] at h
      exact (not_le_of_gt (zero_lt_one : (0 : ENNReal) < 1) h).elim
  obtain ⟨ρ, hρ₀, hρ₁⟩ := exists_between (zero_lt_one : (0 : ENNReal) < 1)
  have hlt : μH[(k : ℝ)] A < ENNReal.ofReal ε := by
    rw [hA]
    exact ENNReal.ofReal_pos.mpr hε
  rw [hausdorffMeasure_apply] at hlt
  have hc := term_lt_of_iSup_lt (term_lt_of_iSup_lt hlt ρ) hρ₀
  simp only [iInf_lt_iff] at hc
  first
  | obtain ⟨U, hcov, hd, hsum⟩ := hc
    refine ⟨_, ?_, U, ?_, ?_, ?_⟩
  | obtain ⟨I, U, hcov, hd, hsum⟩ := hc
    refine ⟨_, ?_, U, ?_, ?_, ?_⟩
  · infer_instance
  · assumption
  · intro i
    first
    | exact lt_of_le_of_lt (hd i) hρ₁
    | exact lt_of_le_of_lt (hcov i) hρ₁
    | exact lt_trans (hd i) hρ₁
    | exact lt_trans (hcov i) hρ₁
  · refine (ENNReal.tsum_le_tsum ?_).trans hsum.le
    intro i
    rcases (U i).eq_empty_or_nonempty with he | he
    · simp [he, hk]
    · simp [he, he.ne_empty, ENNReal.rpow_natCast]

private def NullByDiameter {X : Type} [MetricSpace X] (k : ℕ) (A : Set X) : Prop :=
  ∀ (m : Set X → ENNReal),
    (∀ (ι : Type) [Countable ι] (U : Set X) (V : ι → Set X),
      U ⊆ ⋃ i, V i → m U ≤ ∑' i, m (V i)) →
    ∀ C : ENNReal, C ≠ ⊤ →
    (∀ (U : Set X) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ r) →
      m U ≤ ENNReal.ofReal (r ^ k) * C) →
    m A = 0

private lemma le_of_right_real_bound {a : ENNReal} {r : ℝ} (hr : r < 1)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t : ℝ, r < t → t < 1 → a ≤ ENNReal.ofReal (f t)) :
    a ≤ ENNReal.ofReal (f r) := by
  have ht : Tendsto (fun t => ENNReal.ofReal (f t)) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal (f r))) :=
    (ENNReal.continuous_ofReal.comp hf).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht₁ ht₂
  exact h t ht₁ ht₂

private lemma nullByDiameter_of_hausdorff {X : Type} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} {A : Set X}
    (hA : μH[(k : ℝ)] A = 0) : NullByDiameter k A := by
  intro m hm C hC hbound
  have hpiece (U : Set X) (hd : ediam U < 1) :
      m U ≤ ediam U ^ k * C := by
    have hfin : ediam U ≠ ⊤ :=
      (lt_trans hd ENNReal.one_lt_top).ne
    let r := (ediam U).toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hr' : r < 1 := by
      simpa [r] using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hd
    have hd' (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) :
        dist x y ≤ r := by
      simpa only [r, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using
        ENNReal.toReal_mono hfin (edist_le_ediam_of_mem hx hy)
    have hb : m U ≤ ENNReal.ofReal (r ^ k * C.toReal) := by
      refine le_of_right_real_bound hr'
        (f := fun t : ℝ => t ^ k * C.toReal)
        ((continuous_id.pow k).mul continuous_const) ?_
      intro t hrt ht
      have ht₀ := lt_of_le_of_lt hr hrt
      rw [ENNReal.ofReal_mul (pow_nonneg ht₀.le k), ENNReal.ofReal_toReal hC]
      exact hbound U t ht₀ ht.le fun x hx y hy => (hd' x hx y hy).trans hrt.le
    rw [ENNReal.ofReal_mul (pow_nonneg hr k), ENNReal.ofReal_pow hr,
      ENNReal.ofReal_toReal hC] at hb
    simpa only [r, ENNReal.ofReal_toReal hfin] using hb
  have hzero : m A ≤ ENNReal.ofReal ((0 : ℝ) * C.toReal) := by
    refine le_of_right_real_bound zero_lt_one
      (f := fun t : ℝ => t * C.toReal)
      (continuous_id.mul continuous_const) ?_
    intro ε hε _
    obtain ⟨ι, hι, U, hcover, hdiam, hsum⟩ := exists_small_diameter_cover hA hε
    letI : Countable ι := hι
    rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hC]
    calc
      m A ≤ ∑' i, m (U i) := hm ι A U hcover
      _ ≤ ∑' i, ediam (U i) ^ k * C :=
        ENNReal.tsum_le_tsum fun i => hpiece (U i) (hdiam i)
      _ = (∑' i, ediam (U i) ^ k) * C := by rw [ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal ε * C := mul_le_mul_of_nonneg_right hsum (by positivity)
  simpa using hzero

private lemma nullByDiameter_prod_interval {X : Type} [MetricSpace X]
    {k : ℕ} {A : Set X} (hA : NullByDiameter k A)
    {R : ℝ} (hR : 0 ≤ R) :
    NullByDiameter (k + 1) (A ×ˢ Icc (-R) R) := by
  intro m hm C hC hbound
  refine hA (fun U => m (U ×ˢ Icc (-R) R)) ?_
    (ENNReal.ofReal (2 * R + 1) * C)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) ?_
  · intro ι _ U V hUV
    apply hm ι (U ×ˢ Icc (-R) R) (fun i => V i ×ˢ Icc (-R) R)
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUV hx)
    exact mem_iUnion.mpr ⟨i, hi, ht⟩
  · intro U r hr hr₁ hU
    let N := ⌊(2 * R) / r⌋₊ + 1
    let V : Fin N → Set (X × ℝ) := fun i =>
      U ×ˢ Icc ((i.val : ℝ) * r - R) (((i.val : ℝ) + 1) * r - R)
    have hcover : U ×ˢ Icc (-R) R ⊆ ⋃ i, V i := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      change -R ≤ t ∧ t ≤ R at ht
      let j := ⌊(t + R) / r⌋₊
      have hj : j < N := by
        apply Nat.lt_succ_of_le
        exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) hr.le)
      have hj₀ : (j : ℝ) * r ≤ t + R := by
        apply (le_div_iff₀ hr).mp
        exact Nat.floor_le (div_nonneg (by linarith [ht.1]) hr.le)
      have hj₁ : t + R < ((j : ℝ) + 1) * r := by
        apply (div_lt_iff₀ hr).mp
        exact Nat.lt_floor_add_one _
      refine mem_iUnion.mpr ⟨⟨j, hj⟩, hx, ?_⟩
      change (j : ℝ) * r - R ≤ t ∧ t ≤ ((j : ℝ) + 1) * r - R
      constructor <;> linarith
    have hV (i : Fin N) : m (V i) ≤ ENNReal.ofReal (r ^ (k + 1)) * C := by
      apply hbound (V i) r hr hr₁
      rintro ⟨x, t⟩ hx ⟨y, u⟩ hy
      change x ∈ U ∧ (i.val : ℝ) * r - R ≤ t ∧
        t ≤ ((i.val : ℝ) + 1) * r - R at hx
      change y ∈ U ∧ (i.val : ℝ) * r - R ≤ u ∧
        u ≤ ((i.val : ℝ) + 1) * r - R at hy
      change max (dist x y) (dist t u) ≤ r
      refine max_le (hU x hx.1 y hy.1) ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
    have hN : (N : ℝ) * r ≤ 2 * R + 1 := by
      have hfloor : (⌊(2 * R) / r⌋₊ : ℝ) * r ≤ 2 * R := by
        apply (le_div_iff₀ hr).mp
        exact Nat.floor_le (by positivity)
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
    have hpow : (N : ℝ) * r ^ (k + 1) ≤ (2 * R + 1) * r ^ k := by
      rw [pow_succ, mul_comm (r ^ k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hN (pow_nonneg hr.le k)
    calc
      m (U ×ˢ Icc (-R) R) ≤ ∑' i, m (V i) :=
        hm (Fin N) _ V hcover
      _ ≤ ∑' _i : Fin N, ENNReal.ofReal (r ^ (k + 1)) * C :=
        ENNReal.tsum_le_tsum hV
      _ = ENNReal.ofReal ((N : ℝ) * r ^ (k + 1)) * C := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_assoc]
      _ ≤ ENNReal.ofReal ((2 * R + 1) * r ^ k) * C :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) (by positivity)
      _ = ENNReal.ofReal (r ^ k) * (ENNReal.ofReal (2 * R + 1) * C) := by
        rw [mul_comm (2 * R + 1), ENNReal.ofReal_mul (pow_nonneg hr.le k), mul_assoc]

private def badTranslations {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (U : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ s : EuclideanSpace ℝ (Fin d), ∃ w ∈ K,
    ((s, w 0), w 1) ∈ U ∧ v = s - f w}

private lemma plane_dist_le {w z : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (h₀ : dist (w 0) (z 0) ≤ r) (h₁ : dist (w 1) (z 1) ≤ r) :
    dist w z ≤ 2 * r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [mul_self_le_mul_self dist_nonneg h₀,
    mul_self_le_mul_self dist_nonneg h₁, sq_nonneg r]

private lemma volume_badTranslations_le {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {C : NNReal} (hf : LipschitzOnWith C f K)
    (U : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ))
    (r : ℝ) (hr : 0 < r)
    (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ r) :
    volume (badTranslations K f U) ≤
      ENNReal.ofReal (r ^ d) *
        (ENNReal.ofReal ((2 + 2 * (C : ℝ)) ^ d) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  rcases (badTranslations K f U).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  obtain ⟨s, w, hw, hsw, rfl⟩ := hv
  have hsub : badTranslations K f U ⊆ ball (s - f w) ((2 + 2 * (C : ℝ)) * r) := by
    rintro v ⟨t, z, hz, htz, rfl⟩
    have hd := hU _ htz _ hsw
    change max (max (dist t s) (dist (z 0) (w 0))) (dist (z 1) (w 1)) ≤ r at hd
    obtain ⟨hd₀, hd₁⟩ := max_le_iff.mp hd
    obtain ⟨hts, hd₂⟩ := max_le_iff.mp hd₀
    have hzw := plane_dist_le hr.le hd₂ hd₁
    have hfw : dist (f z) (f w) ≤ (C : ℝ) * (2 * r) :=
      (hf.dist_le_mul z hz w hw).trans
        (mul_le_mul_of_nonneg_left hzw (by positivity))
    apply mem_ball.mpr
    rw [dist_eq_norm, sub_sub_sub_comm]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith
  calc
    volume (badTranslations K f U) ≤
        volume (ball (s - f w) ((2 + 2 * (C : ℝ)) * r)) := measure_mono hsub
    _ = ENNReal.ofReal (((2 + 2 * (C : ℝ)) * r) ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _
        (by positivity : 0 < (2 + 2 * (C : ℝ)) * r)]
      simp [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 + 2 * (C : ℝ)) * r)]
    _ = _ := by
      rw [mul_comm (2 + 2 * (C : ℝ)), mul_pow,
        ENNReal.ofReal_mul (pow_nonneg hr.le d), mul_assoc]

private lemma volume_badTranslations_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)}
    {C : NNReal} (hf : LipschitzOnWith C f K)
    {A : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ)}
    (hA : NullByDiameter d A) :
    volume (badTranslations K f A) = 0 := by
  have hvol : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top
  refine hA (fun U => volume (badTranslations K f U)) ?_
    (ENNReal.ofReal ((2 + 2 * (C : ℝ)) ^ d) *
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) ?_
  · intro ι _ U V hUV
    have hsub : badTranslations K f U ⊆ ⋃ i, badTranslations K f (V i) := by
      rintro v ⟨s, w, hw, hsw, hv⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUV hsw)
      exact mem_iUnion.mpr ⟨i, s, w, hw, hi, hv⟩
    exact le_trans (measure_mono hsub) (measure_iUnion_le _)
  · intro U r hr _ hU
    exact volume_badTranslations_le hf U r hr hU

/-- For `n ≥ 1` there are arbitrarily small translations that move a Lipschitz image of a bounded planar set off a set of
`(n - 1)`-dimensional measure zero in a space of dimension `n + 1`. -/
theorem exists_translation_avoiding {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : μH[(n : ℝ) - 1] S = 0) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1))} {C : NNReal}
    (hf : LipschitzOnWith C f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 1)), ‖v‖ < ε ∧ ∀ w ∈ K, f w + v ∉ S := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hS' : μH[((n - 1 : ℕ) : ℝ)] S = 0 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact hS
  have hprod := nullByDiameter_prod_interval
    (nullByDiameter_prod_interval (nullByDiameter_of_hausdorff hS') (abs_nonneg R))
    (abs_nonneg R)
  rw [Nat.sub_add_cancel hn] at hprod
  have hbad := volume_badTranslations_zero hf hprod
  have hcoord (w : EuclideanSpace ℝ (Fin 2)) (hw : w ∈ K) (i : Fin 2) :
      w i ∈ Icc (-|R|) |R| := by
    have hw' : ‖w‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using hR hw
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le w i).trans (hw'.trans (le_abs_self R))
  by_contra h
  have hsub : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε ⊆
      badTranslations K f ((S ×ˢ Icc (-|R|) |R|) ×ˢ Icc (-|R|) |R|) := by
    intro v hv
    have hv' : ‖v‖ < ε := by
      simpa only [mem_ball, dist_zero_right] using hv
    have hfail : ¬ ∀ w ∈ K, f w + v ∉ S := fun ha => h ⟨v, hv', ha⟩
    push_neg at hfail
    obtain ⟨w, hw, hs⟩ := hfail
    refine ⟨f w + v, w, hw, ⟨⟨hs, hcoord w hw 0⟩, hcoord w hw 1⟩, ?_⟩
    rw [add_sub_cancel_left]
  have hpos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self hε⟩
  exact (not_lt_of_ge ((measure_mono hsub).trans hbad.le)) hpos

private def coneImage {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (U : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∃ (z : EuclideanSpace ℝ (Fin d)) (a b : ℝ), ((z, a), b) ∈ U ∧ ‖z - p‖ ≤ R ∧ |b| ≤ R ∧
    w = p + a • v + b • (z - p)}

private lemma volume_coneImage_le {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R)
    (U : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ)) (r : ℝ) (hr : 0 < r)
    (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ r) :
    volume (coneImage p v R U) ≤ ENNReal.ofReal (r ^ d) *
      (ENNReal.ofReal ((‖v‖ + 2 * R + 1) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  rcases (coneImage p v R U).eq_empty_or_nonempty with he | ⟨w, hw⟩
  · simp [he]
  obtain ⟨z, a, b, hU₁, hz, hb, rfl⟩ := hw
  have hsub : coneImage p v R U ⊆ ball (p + a • v + b • (z - p)) ((‖v‖ + 2 * R + 1) * r) := by
    rintro _ ⟨z', a', b', hU₂, hz', hb', rfl⟩
    have hd := hU _ hU₂ _ hU₁
    change max (max (dist z' z) (dist a' a)) (dist b' b) ≤ r at hd
    obtain ⟨hd₀, hdb⟩ := max_le_iff.mp hd
    obtain ⟨hdz, hda⟩ := max_le_iff.mp hd₀
    rw [Real.dist_eq] at hda hdb
    rw [dist_eq_norm] at hdz
    have h1 : p + a' • v + b' • (z' - p) - (p + a • v + b • (z - p)) =
        (a' - a) • v + (b' - b) • (z' - p) + b • (z' - z) := by
      module
    rw [mem_ball, dist_eq_norm, h1]
    have h2 : ‖(a' - a) • v‖ ≤ r * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have h3 : ‖(b' - b) • (z' - p)‖ ≤ r * R := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have h4 : ‖b • (z' - z)‖ ≤ R * r := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have h5 := norm_add₃_le (a := (a' - a) • v) (b := (b' - b) • (z' - p)) (c := b • (z' - z))
    nlinarith
  calc volume (coneImage p v R U)
      ≤ volume (ball (p + a • v + b • (z - p)) ((‖v‖ + 2 * R + 1) * r)) := measure_mono hsub
    _ = ENNReal.ofReal (((‖v‖ + 2 * R + 1) * r) ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < (‖v‖ + 2 * R + 1) * r)]
      simp [ENNReal.ofReal_pow (by positivity : 0 ≤ (‖v‖ + 2 * R + 1) * r)]
    _ = _ := by
      rw [mul_comm (‖v‖ + 2 * R + 1), mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le d), mul_assoc]

/-- The planes through the line `p + ℝ v` and the points of a set of `(n - 1)`-dimensional measure zero fill
only a null set of the space of dimension `n + 1`. -/
theorem volume_cone_zero {n : ℕ} (hn : 1 ≤ n) {Z : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hZ : μH[(n : ℝ) - 1] Z = 0) (p v : EuclideanSpace ℝ (Fin (n + 1))) :
    volume {w : EuclideanSpace ℝ (Fin (n + 1)) | ∃ z ∈ Z, ∃ a b : ℝ, w = p + a • v + b • (z - p)} = 0 := by
  have hZ' : μH[((n - 1 : ℕ) : ℝ)] Z = 0 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    exact hZ
  have hvol : volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≠ ⊤ :=
    ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).measure_lt_top).ne
  have hR : ∀ R : ℕ, volume (coneImage p v R ((Z ×ˢ Icc (-(R : ℝ)) R) ×ˢ Icc (-(R : ℝ)) R)) = 0 := by
    intro R
    have hprod := nullByDiameter_prod_interval
      (nullByDiameter_prod_interval (nullByDiameter_of_hausdorff hZ') (Nat.cast_nonneg R))
      (Nat.cast_nonneg R)
    rw [Nat.sub_add_cancel hn] at hprod
    refine hprod (fun U => volume (coneImage p v R U)) ?_
      (ENNReal.ofReal ((‖v‖ + 2 * R + 1) ^ (n + 1)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) ?_
    · intro ι _ U V hUV
      have hsub : coneImage p v R U ⊆ ⋃ i, coneImage p v R (V i) := by
        rintro w ⟨z, a, b, h1, h2⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hUV h1)
        exact mem_iUnion.mpr ⟨i, z, a, b, hi, h2⟩
      exact le_trans (measure_mono hsub) (measure_iUnion_le _)
    · intro U r hr _ hU
      exact volume_coneImage_le p v (Nat.cast_nonneg R) U r hr hU
  refine measure_mono_null ?_ (measure_iUnion_null hR)
  rintro w ⟨z, hz, a, b, rfl⟩
  obtain ⟨R, hR'⟩ := exists_nat_ge (max (max ‖z - p‖ |a|) |b|)
  obtain ⟨h1, h2⟩ := max_le_iff.1 hR'
  obtain ⟨h3, h4⟩ := max_le_iff.1 h1
  exact mem_iUnion.2 ⟨R, z, a, b, ⟨⟨hz, abs_le.1 h4⟩, abs_le.1 h2⟩, h3, h2, rfl⟩

private lemma uniform_neighborhood_of_compact {X Y : Type}
    [TopologicalSpace X] [MetricSpace Y] {D : Set X} (hD : IsCompact D)
    {V : Set (X × Y)} (hV : IsOpen V) {y : Y}
    (hy : ∀ x ∈ D, (x, y) ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, ∀ z : Y, dist z y < δ → (x, z) ∈ V := by
  have hsub : D ×ˢ ({y} : Set Y) ⊆ V := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    change z = y at hz
    subst z
    exact hy x hx
  obtain ⟨u, v, hu, hv, hDu, hyv, huv⟩ :=
    generalized_tube_lemma hD isCompact_singleton hV hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv y (hyv (mem_singleton y))
  exact ⟨δ, hδ, fun x hx z hz => huv ⟨hDu hx, hball (mem_ball.mpr hz)⟩⟩

private lemma exists_inner_radius {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hSc : IsClosed S)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : Continuous f)
    (hcirc : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∉ S) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∈ S → ‖w‖ < r := by
  let D := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let A := D ∩ f ⁻¹' S
  have hA : IsCompact A :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter_right
      (hSc.preimage hf)
  by_cases hne : A.Nonempty
  · obtain ⟨w, hw, hmax⟩ := hA.exists_isMaxOn hne continuous_norm.continuousOn
    have hw₁ : ‖w‖ ≤ 1 := by
      simpa only [D, mem_closedBall, dist_zero_right] using hw.1
    have hw₂ : ‖w‖ ≠ 1 := by
      intro heq
      have hsph : w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simpa only [mem_sphere, dist_zero_right] using heq
      exact hcirc w hsph hw.2
    obtain ⟨r, hwr, hr⟩ := exists_between (lt_of_le_of_ne hw₁ hw₂)
    refine ⟨r, lt_of_le_of_lt (norm_nonneg w) hwr, hr, ?_⟩
    intro z hz hzs
    exact lt_of_le_of_lt (hmax (show z ∈ A from ⟨hz, hzs⟩)) hwr
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro w hw hs
    exact (hne ⟨w, hw, hs⟩).elim

private lemma exists_smooth_disk_cutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ w, 0 ≤ χ w) ∧ (∀ w, χ w ≤ 1) ∧
      (∀ w, ‖w‖ ≤ r → χ w = 1) ∧ (∀ w, R ≤ ‖w‖ → χ w = 0) := by
  have hden : 0 < R ^ 2 - r ^ 2 := by nlinarith
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w => Real.smoothTransition ((R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 - r ^ 2))
  have hχ : ContDiff ℝ ∞ χ := by
    have hs : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => ‖w‖ ^ 2) :=
      contDiff_id.norm_sq (𝕜 := ℝ)
    have ha : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) =>
        (R ^ 2 - ‖w‖ ^ 2) / (R ^ 2 - r ^ 2)) :=
      (contDiff_const.sub hs).div_const _
    have ht : ContDiff ℝ ∞ Real.smoothTransition := by
      apply Real.smoothTransition.contDiff
    exact ht.comp ha
  refine ⟨χ, hχ, ?_, ?_, ?_, ?_⟩
  · intro w
    unfold χ
    apply Real.smoothTransition.nonneg
  · intro w
    unfold χ
    apply Real.smoothTransition.le_one
  · intro w hw
    unfold χ
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_self_le_mul_self (norm_nonneg w) hw]
  · intro w hw
    unfold χ
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    nlinarith [mul_self_le_mul_self (hr.trans hrR).le hw]

private lemma smooth_lipschitz_closed_disk {n : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiff ℝ ∞ f) :
    ∃ C : NNReal, LipschitzOnWith C f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hfd : ContDiffOn ℝ ∞ f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hf.contDiffOn
  have hcompact := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hconv := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  apply hfd.exists_lipschitzOnWith <;> first | exact hcompact | exact hconv | simp

/-- **A disk avoids the singular set.**  Let `S` be a closed set of `(n - 1)`-dimensional measure zero in a
space of dimension `n + 1`, `n ≥ 1`.  A smooth disk in the open set `B` whose boundary circle does not meet `S`
can be changed a little, away from the circle, so that it stays in `B` and avoids `S`. -/
theorem exists_disk_avoiding {n : ℕ} (hn : 1 ≤ n) {S B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : μH[(n : ℝ) - 1] S = 0) (hSc : IsClosed S) (hB : IsOpen B)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1))} (hf : ContDiff ℝ ∞ f)
    (hfB : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∈ B)
    (hcirc : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1)), ContDiff ℝ ∞ g ∧
      (∃ r < 1, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, r ≤ ‖w‖ → g w = f w) ∧
      ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g w ∈ B ∧ g w ∉ S ∧ ‖g w - f w‖ < ε := by
  let D := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  obtain ⟨r, hr, hr₁, hinner⟩ := exists_inner_radius hSc hf.continuous hcirc
  obtain ⟨R, hrR, hR₁⟩ := exists_between hr₁
  let V : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n + 1))) :=
    {p | f p.1 + p.2 ∈ B ∧ (‖p.1‖ < r ∨ f p.1 + p.2 ∉ S)}
  have hV : IsOpen V := by
    have hadd : Continuous (fun p :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (n + 1)) =>
        f p.1 + p.2) :=
      (hf.continuous.comp continuous_fst).add continuous_snd
    exact (hB.preimage hadd).inter
      ((isOpen_lt continuous_fst.norm continuous_const).union
        (hSc.isOpen_compl.preimage hadd))
  have hDV : ∀ w ∈ D, (w, (0 : EuclideanSpace ℝ (Fin (n + 1)))) ∈ V := by
    intro w hw
    change f w + 0 ∈ B ∧ (‖w‖ < r ∨ f w + 0 ∉ S)
    rw [add_zero]
    refine ⟨hfB w hw, ?_⟩
    by_cases hs : f w ∈ S
    · exact Or.inl (hinner w hw hs)
    · exact Or.inr hs
  obtain ⟨δ, hδ, hnear⟩ := uniform_neighborhood_of_compact hD hV hDV
  obtain ⟨χ, hχ, hχ₀, hχ₁, hχin, hχout⟩ := exists_smooth_disk_cutoff hr hrR
  obtain ⟨C, hC⟩ := smooth_lipschitz_closed_disk hf
  obtain ⟨v, hv, havoid⟩ :=
    exists_translation_avoiding hn hS hD.isBounded hC (lt_min hδ hε)
  have hvδ : ‖v‖ < δ := lt_of_lt_of_le hv (min_le_left _ _)
  have hvε : ‖v‖ < ε := lt_of_lt_of_le hv (min_le_right _ _)
  have hshift (w : EuclideanSpace ℝ (Fin 2)) : ‖χ w • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ₀ w)]
    exact mul_le_of_le_one_left (norm_nonneg v) (hχ₁ w)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w => f w + χ w • v
  have hg : ContDiff ℝ ∞ g := hf.add (hχ.smul contDiff_const)
  refine ⟨g, hg, ⟨R, hR₁, ?_⟩, ?_⟩
  · intro w _ hw
    change f w + χ w • v = f w
    rw [hχout w hw, zero_smul, add_zero]
  · intro w hw
    have hd : dist (χ w • v) 0 < δ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hshift w) hvδ
    have hgood := hnear w hw (χ w • v) hd
    change f w + χ w • v ∈ B ∧
      (‖w‖ < r ∨ f w + χ w • v ∉ S) at hgood
    refine ⟨hgood.1, ?_, ?_⟩
    · rcases hgood.2 with hwr | hs
      · change f w + χ w • v ∉ S
        rw [hχin w hwr.le, one_smul]
        exact havoid w hw
      · exact hs
    · change ‖f w + χ w • v - f w‖ < ε
      rw [add_sub_cancel_left]
      exact lt_of_le_of_lt (hshift w) hvε

end FreeBoundaryYau
