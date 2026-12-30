-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exclusion of boundary-parallel touching by deleting a wedge

Two estimates of Section 3.2.  Near a touching point the height of the boundary graph is at most
`(2 / 3) L |y - z₀| ^ (3 / 2)`, and a differential inequality shows that deleting a wedge over a ball
of a suitable radius lowers the functional.
-/

@[expose] public section

open Set MeasureTheory Metric Filter
open scoped Topology

namespace FreeBoundaryYau

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero]
  · rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add h, Real.rpow_one]

/-- **The height near a touching point.**  A nonnegative function that vanishes at `z₀`, with a
derivative that is Hölder continuous with exponent one half at `z₀`, is at most
`(2 / 3) L |y - z₀| ^ (3 / 2)`. -/
theorem height_le_of_touching {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ}
    {u' : E → E →L[ℝ] ℝ} {z₀ : E} {r L : ℝ} (hu : ∀ y ∈ ball z₀ r, HasFDerivAt u (u' y) y)
    (hL : ∀ y ∈ ball z₀ r, ‖u' y - u' z₀‖ ≤ L * ‖y - z₀‖ ^ (1 / 2 : ℝ)) (h0 : u z₀ = 0)
    (hnonneg : ∀ y ∈ ball z₀ r, 0 ≤ u y) {y : E} (hy : y ∈ ball z₀ r) :
    u y ≤ 2 / 3 * L * ‖y - z₀‖ ^ (3 / 2 : ℝ) := by
  let v := y - z₀
  have hv : ‖v‖ < r := by
    simpa only [v, mem_ball, dist_eq_norm] using hy
  have hr : 0 < r := (norm_nonneg v).trans_lt hv
  have hz : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hmin : IsLocalMin u z₀ := by
    filter_upwards [ball_mem_nhds z₀ hr] with x hx
    exact h0.le.trans (hnonneg x hx)
  have hz' : u' z₀ = 0 := hmin.hasFDerivAt_eq_zero (hu z₀ hz)
  let p : ℝ → E := fun t => z₀ + t • v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add z₀
  have hp_norm (t : ℝ) (ht : 0 ≤ t) : ‖p t - z₀‖ = t * ‖v‖ := by
    simp [p, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hp_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm, hp_norm t ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => u (p x)) (u' (p t) v) t := by
    exact (hu _ (hp_mem t ht)).comp_hasDerivAt t (hp t)
  let A : ℝ := 2 / 3 * L * ‖v‖ ^ (3 / 2 : ℝ)
  let F : ℝ → ℝ := fun t => u (p t) - A * t ^ (3 / 2 : ℝ)
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F
        (u' (p t) v - A * ((3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1))) t := by
    have hd : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1)) t := by
      apply Real.hasDerivAt_rpow_const
      right
      norm_num
    exact (hg t ht).sub (hd.const_mul A)
  have hanti : AntitoneOn F (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      exact (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hF t htc).deriv, sub_nonpos]
      have hb := hL _ (hp_mem t htc)
      rw [hz', sub_zero, hp_norm t htc.1,
        Real.mul_rpow htc.1 (norm_nonneg v)] at hb
      calc
        u' (p t) v ≤ ‖u' (p t) v‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        _ ≤ ‖u' (p t)‖ * ‖v‖ := (u' (p t)).le_opNorm v
        _ ≤ L * (t ^ (1 / 2 : ℝ) * ‖v‖ ^ (1 / 2 : ℝ)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg v)
        _ = A * ((3 / 2 : ℝ) * t ^ ((3 / 2 : ℝ) - 1)) := by
          dsimp only [A]
          rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
            rpow_three_halves (norm_nonneg v)]
          ring
  have hp0 : p 0 = z₀ := by simp [p]
  have hp1 : p 1 = y := by
    simp only [p, v, one_smul]
    abel
  have h := hanti (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [F, hp0, hp1, h0, Real.one_rpow, mul_one,
    Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero,
    sub_zero, sub_nonpos, A, v] using h

private lemma exists_differentiable_between {f : ℝ → ℝ} (hf : Monotone f)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, DifferentiableAt ℝ f s := by
  by_contra h
  have hne : ∀ᵐ s : ℝ, s ∉ Ioo a b := by
    filter_upwards [hf.ae_differentiableAt] with s hs
    exact fun hmem => h ⟨s, hmem, hs⟩
  have hz : volume (Ioo a b) = 0 := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hne
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  linarith

private lemma volume_split {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n)))
    (hA : volume A < ⊤) (hB : MeasurableSet B) :
    (volume (A ∩ B)).toReal + (volume (A \ B)).toReal = (volume A).toReal := by
  have h₁ : volume (A ∩ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hA).ne
  have h₂ : volume (A \ B) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono diff_subset) hA).ne
  rw [← ENNReal.toReal_add h₁ h₂, measure_inter_add_diff _ hB]

private lemma ball_sub_inter_monotone {n : ℕ} (G : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    Monotone (fun t : ℝ =>
      (volume (ball y t)).toReal - (volume (G ∩ ball y t)).toReal) := by
  intro a b hab
  have hsub : ball y a ⊆ ball y b := ball_subset_ball hab
  have hfin : volume (ball y b) < ⊤ := by
    apply measure_ball_lt_top
  have hfin' : volume (G ∩ ball y b) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) hfin
  have h₁ := volume_split (ball y b) (ball y a) hfin measurableSet_ball
  have h₂ := volume_split (G ∩ ball y b) (ball y a) hfin' measurableSet_ball
  rw [inter_eq_self_of_subset_right hsub] at h₁
  rw [inter_assoc, inter_eq_self_of_subset_right hsub] at h₂
  have hdiff : (G ∩ ball y b) \ ball y a ⊆ ball y b \ ball y a := by
    intro x hx
    exact ⟨hx.1.2, hx.2⟩
  have hle : (volume ((G ∩ ball y b) \ ball y a)).toReal ≤
      (volume (ball y b \ ball y a)).toReal :=
    ENNReal.toReal_mono
      (lt_of_le_of_lt (measure_mono diff_subset) hfin).ne (measure_mono hdiff)
  change (volume (ball y a)).toReal - (volume (G ∩ ball y a)).toReal ≤
    (volume (ball y b)).toReal - (volume (G ∩ ball y b)).toReal
  linarith only [h₁, h₂, hle]

private lemma euclidean_ball_volume {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    (volume (ball y t)).toReal =
      t ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume y ht, ENNReal.toReal_mul]
  simp [ENNReal.toReal_ofReal, pow_nonneg ht.le, ht.le]

private lemma exists_inter_ball_deriv_bound {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) (G : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (hG : ball y r ⊆ G) :
    ∃ s ∈ Ioo r (2 * r),
      DifferentiableAt ℝ (fun t => (volume (G ∩ ball y t)).toReal) s ∧
      0 < (volume (G ∩ ball y s)).toReal ∧
      r * deriv (fun t => (volume (G ∩ ball y t)).toReal) s ≤
        (n : ℝ) * 2 ^ n * (volume (G ∩ ball y s)).toReal := by
  let φ : ℝ → ℝ := fun t => (volume (G ∩ ball y t)).toReal
  let B : ℝ → ℝ := fun t => (volume (ball y t)).toReal
  let ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  have hB (t : ℝ) (ht : 0 < t) : B t = t ^ n * ω :=
    euclidean_ball_volume y ht
  have hφ : Monotone φ := by
    intro a b hab
    have hsub : ball y a ⊆ ball y b := ball_subset_ball hab
    have hfin : volume (ball y b) < ⊤ := by
      apply measure_ball_lt_top
    have hsub' : G ∩ ball y a ⊆ G ∩ ball y b := by
      intro x hx
      exact ⟨hx.1, hsub hx.2⟩
    exact ENNReal.toReal_mono
      (lt_of_le_of_lt (measure_mono inter_subset_right) hfin).ne
      (measure_mono hsub')
  have hbase : φ r = B r := by
    dsimp only [φ, B]
    rw [inter_eq_self_of_subset_right hG]
  have hpos : 0 < φ r := by
    rw [hbase]
    change 0 < (volume (ball y r)).toReal
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos volume y hr).ne'
    · apply ne_of_lt
      apply measure_ball_lt_top
  obtain ⟨s, hs, hd⟩ := exists_differentiable_between hφ
    (show r < 2 * r by linarith)
  have hspos : 0 < s := hr.trans hs.1
  have hφpos : 0 < φ s := hpos.trans_le (hφ hs.1.le)
  refine ⟨s, hs, hd, hφpos, ?_⟩
  have hder : HasDerivAt B ((n : ℝ) * s ^ (n - 1) * ω) s := by
    have heq : B =ᶠ[𝓝 s] (fun t => t ^ n * ω) := by
      filter_upwards [Ioi_mem_nhds hspos] with t ht
      exact hB t ht
    have hpow : HasDerivAt (fun t : ℝ => t ^ n)
        ((n : ℝ) * s ^ (n - 1)) s := by
      apply hasDerivAt_pow
    exact (hpow.mul_const ω).congr_of_eventuallyEq heq
  have hmono : Monotone (fun t => B t - φ t) :=
    ball_sub_inter_monotone G y
  have hcmp : deriv φ s ≤ (n : ℝ) * s ^ (n - 1) * ω := by
    have hnn : 0 ≤ deriv (fun t => B t - φ t) s := by
      apply hmono.deriv_nonneg
    have hdiff : HasDerivAt (fun t => B t - φ t)
        ((n : ℝ) * s ^ (n - 1) * ω - deriv φ s) s :=
      hder.sub hd.hasDerivAt
    rw [hdiff.deriv] at hnn
    exact sub_nonneg.mp hnn
  change r * deriv φ s ≤ (n : ℝ) * 2 ^ n * φ s
  calc
    r * deriv φ s ≤ r * ((n : ℝ) * s ^ (n - 1) * ω) :=
      mul_le_mul_of_nonneg_left hcmp hr.le
    _ ≤ s * ((n : ℝ) * s ^ (n - 1) * ω) :=
      mul_le_mul_of_nonneg_right hs.1.le (by positivity)
    _ = (n : ℝ) * (s ^ n * ω) := by
      have hpow : s ^ (n - 1) * s = s ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [← hpow]
      ring
    _ ≤ (n : ℝ) * ((2 * r) ^ n * ω) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hspos.le hs.2.le n) hω)
        (Nat.cast_nonneg _)
    _ = (n : ℝ) * 2 ^ n * φ r := by
      rw [hbase, hB r hr, mul_pow]
      ring
    _ ≤ (n : ℝ) * 2 ^ n * φ s :=
      mul_le_mul_of_nonneg_left (hφ hs.1.le) (by positivity)

/-- **The radius of the wedge.**  Let `n ≥ 1`.  Let `G` be the set where the height is positive and let `φ s` be the
volume of `G ∩ B_s(y₀)`.  In the paper `- (c₁ - C₁ m r₀ ^ (3 / 2)) φ(s) + C₁ r₀ ^ (3 / 2) φ'(s)` bounds the
change of the functional under the deletion of the wedge over `B_s(y₀)`.  If `r₀` is small and
`B_{r₀}(y₀) ⊆ G`, then this expression is negative for some `s` between `r₀` and `2 r₀`. -/
theorem exists_wedge_radius {n : ℕ} (hn : 1 ≤ n) {c₁ C₁ m : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ r₀, 0 < r₀ → r₀ < r → ∀ (G : Set (EuclideanSpace ℝ (Fin n))) (y₀ : _),
      MeasurableSet G → ball y₀ r₀ ⊆ G → ∃ s ∈ Ioo r₀ (2 * r₀),
        DifferentiableAt ℝ (fun s => (volume (G ∩ ball y₀ s)).toReal) s ∧
        -(c₁ - C₁ * m * r₀ ^ (3 / 2 : ℝ)) * (volume (G ∩ ball y₀ s)).toReal +
          C₁ * r₀ ^ (3 / 2 : ℝ) * deriv (fun s => (volume (G ∩ ball y₀ s)).toReal) s < 0 := by
  let f : ℝ → ℝ := fun t =>
    C₁ * (m * t + (n : ℝ) * 2 ^ n) * t ^ (1 / 2 : ℝ)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop (disch := norm_num)
  have hf0 : f 0 < c₁ := by
    simpa [f, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hc₁
  have hnh : f ⁻¹' Iio c₁ ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Iio.preimage hf).mem_nhds hf0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnh
  refine ⟨r, hr, ?_⟩
  intro r₀ hr₀ hr₀r G y₀ _ hG
  have hmem : r₀ ∈ ball (0 : ℝ) r := by
    simpa [mem_ball, Real.dist_eq, abs_of_pos hr₀] using hr₀r
  have hsmall : f r₀ < c₁ := hball hmem
  dsimp only [f] at hsmall
  obtain ⟨s, hs, hd, hpos, hbound⟩ :=
    exists_inter_ball_deriv_bound hn hr₀ G y₀ hG
  refine ⟨s, hs, hd, ?_⟩
  rw [rpow_three_halves hr₀.le]
  have hweak := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ C₁ * r₀ ^ (1 / 2 : ℝ) by positivity)
  have hstrict := mul_lt_mul_of_pos_right hsmall hpos
  linear_combination hweak + hstrict

end FreeBoundaryYau
