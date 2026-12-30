-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The radial inequality in Step 4 of the proof of Theorem 2.1

A positive function `f` on `(0, 1)` with `f'' + (n - 1) / r * f' ≤ 0` becomes concave in the
variable `τ = r ^ (2 - n)`.  A positive concave function on a half line cannot tend to zero.  So
`f r → 0` as `r → 0` is impossible.
-/

@[expose] public section

open Filter Topology Set

namespace FreeBoundaryYau

/-- A positive concave function on a half line does not tend to zero at infinity. -/
theorem not_tendsto_zero_of_concaveOn {F : ℝ → ℝ} {a : ℝ} (hF : ConcaveOn ℝ (Ioi a) F)
    (hpos : ∀ τ ∈ Ioi a, 0 < F τ) : ¬ Tendsto F atTop (𝓝 0) := by
  intro hlim
  have h1 : a + 1 ∈ Ioi a := by simp
  have hF1 := hpos _ h1
  obtain ⟨τ₂, hτ₂, hlt⟩ :=
    ((eventually_gt_atTop (a + 1)).and (hlim.eventually_lt_const hF1)).exists
  set τ₁ := a + 1 with hτ₁
  have hτ₂a : τ₂ ∈ Ioi a := lt_trans h1 hτ₂
  have hgap : 0 < F τ₁ - F τ₂ := by linarith
  -- a point so far out that the chord from `τ₁` lies above `F τ₂`
  obtain ⟨τ, hτ, hfar⟩ := ((eventually_gt_atTop τ₂).and
    (eventually_gt_atTop ((τ₂ * F τ₁ - τ₁ * F τ₂) / (F τ₁ - F τ₂)))).exists
  rw [div_lt_iff₀ hgap] at hfar
  have hτa : τ ∈ Ioi a := lt_trans hτ₂a hτ
  have hd : 0 < τ - τ₁ := by linarith
  have hsum : (τ - τ₂) / (τ - τ₁) + (τ₂ - τ₁) / (τ - τ₁) = 1 := by
    rw [← add_div]; field_simp; ring
  have hconv := hF.2 h1 hτa (div_nonneg (by linarith : 0 ≤ τ - τ₂) hd.le)
    (div_nonneg (by linarith : 0 ≤ τ₂ - τ₁) hd.le) hsum
  have hpt : ((τ - τ₂) / (τ - τ₁)) • τ₁ + ((τ₂ - τ₁) / (τ - τ₁)) • τ = τ₂ := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at hconv
  simp only [smul_eq_mul] at hconv
  have h2 : 0 < (τ₂ - τ₁) / (τ - τ₁) * F τ :=
    mul_pos (div_pos (by linarith) hd) (hpos _ hτa)
  have h3 : (τ - τ₂) / (τ - τ₁) * F τ₁ < F τ₂ := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at h3
  nlinarith

/-- The radial differential inequality `f'' + (n - 1) / r * f' ≤ 0` for `r₀ < r < 1` says that
`τ ↦ f (τ ^ (1 / (2 - n)))` is concave for `1 < τ < T`, where `r₀ = T ^ (1 / (2 - n))`. -/
theorem concaveOn_radial_Ioo {n : ℝ} (hn : 2 < n) {T : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ r ∈ Ioo (T ^ (1 / (2 - n))) 1, HasDerivAt f (f₁ r) r)
    (hf₁ : ∀ r ∈ Ioo (T ^ (1 / (2 - n))) 1, HasDerivAt f₁ (f₂ r) r)
    (hode : ∀ r ∈ Ioo (T ^ (1 / (2 - n))) 1, f₂ r + (n - 1) / r * f₁ r ≤ 0) :
    ConcaveOn ℝ (Ioo 1 T) fun τ : ℝ => f (τ ^ (1 / (2 - n))) := by
  set s : ℝ := 1 / (2 - n) with hs
  have hs0 : s < 0 := one_div_neg.2 (by linarith)
  have hmem : ∀ τ ∈ Ioo (1 : ℝ) T, τ ^ s ∈ Ioo (T ^ s) 1 := fun τ hτ =>
    ⟨Real.rpow_lt_rpow_of_neg (one_pos.trans hτ.1) hτ.2 hs0, Real.rpow_lt_one_of_one_lt_of_neg hτ.1 hs0⟩
  have hpow : ∀ (q : ℝ), ∀ τ ∈ Ioo (1 : ℝ) T, HasDerivAt (fun τ : ℝ => τ ^ q) (q * τ ^ (q - 1)) τ :=
    fun q τ hτ => Real.hasDerivAt_rpow_const (Or.inl (one_pos.trans hτ.1).ne')
  have hF : ∀ τ ∈ Ioo (1 : ℝ) T,
      HasDerivAt (fun τ : ℝ => f (τ ^ s)) (f₁ (τ ^ s) * (s * τ ^ (s - 1))) τ :=
    fun τ hτ => (hf _ (hmem τ hτ)).comp τ (hpow s τ hτ)
  have hF₁ : ∀ τ ∈ Ioo (1 : ℝ) T,
      HasDerivAt (fun τ : ℝ => f₁ (τ ^ s) * (s * τ ^ (s - 1)))
        (f₂ (τ ^ s) * (s * τ ^ (s - 1)) * (s * τ ^ (s - 1))
          + f₁ (τ ^ s) * (s * ((s - 1) * τ ^ (s - 1 - 1)))) τ :=
    fun τ hτ => ((hf₁ _ (hmem τ hτ)).comp τ (hpow s τ hτ)).mul ((hpow (s - 1) τ hτ).const_mul s)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo 1 T)
    (fun τ hτ => (hF τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hF τ (interior_subset hτ)).hasDerivWithinAt)
    (fun τ hτ => (hF₁ τ (interior_subset hτ)).hasDerivWithinAt) fun τ hτ => ?_
  have hτ1 : τ ∈ Ioo (1 : ℝ) T := interior_subset hτ
  have hτ0 : 0 < τ := one_pos.trans hτ1.1
  have hr : 0 < τ ^ s := Real.rpow_pos_of_pos hτ0 s
  have hn1 : n - 1 = (s - 1) / s := by
    have h2n : 2 - n ≠ 0 := by linarith
    rw [hs]; field_simp; ring
  have e1 : τ ^ (s - 1) * τ ^ (s - 1) = τ ^ (s - 1 - 1) * τ ^ s := by
    rw [← Real.rpow_add hτ0, ← Real.rpow_add hτ0]; ring_nf
  have key : f₂ (τ ^ s) * (s * τ ^ (s - 1)) * (s * τ ^ (s - 1))
        + f₁ (τ ^ s) * (s * ((s - 1) * τ ^ (s - 1 - 1)))
      = s ^ 2 * (τ ^ (s - 1) * τ ^ (s - 1))
        * (f₂ (τ ^ s) + (n - 1) / τ ^ s * f₁ (τ ^ s)) := by
    have hs0' : s ≠ 0 := hs0.ne
    rw [hn1, e1]
    have : f₂ (τ ^ s) * (s * τ ^ (s - 1)) * (s * τ ^ (s - 1))
        = s ^ 2 * (τ ^ (s - 1) * τ ^ (s - 1)) * f₂ (τ ^ s) := by ring
    rw [this, e1]
    field_simp
  rw [key]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hode _ (hmem τ hτ1))

/-- A function whose radial transform is concave for `1 < τ < T` for every `T` has a radial transform that is
concave for `1 < τ`. -/
theorem concaveOn_Ioi_of_Ioo {F : ℝ → ℝ} (h : ∀ T, 1 < T → ConcaveOn ℝ (Ioo 1 T) F) :
    ConcaveOn ℝ (Ioi 1) F := by
  refine ⟨convex_Ioi 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : x ∈ Ioo 1 (max x y + 1) := ⟨hx, by linarith [le_max_left x y]⟩
  have hy' : y ∈ Ioo 1 (max x y + 1) := ⟨hy, by linarith [le_max_right x y]⟩
  exact (h _ (hx'.1.trans hx'.2)).2 hx' hy' ha hb hab

/-- **Radial contradiction for limits** (Step 4 of the proof of Theorem 2.1, the two-sided case).  Let `f` be
positive on `(0, 1)`.  Suppose that for every `r₀` the function `f` is on `(r₀, 1)` a pointwise limit of
functions `g k` with `g'' + (n - 1) / r * g' ≤ 0`, as it is for the minimum of two solutions and its
regularizations.  Then `f` does not tend to zero at the origin, when `n > 2`. -/
theorem not_tendsto_of_limits {n : ℝ} (hn : 2 < n) {f : ℝ → ℝ}
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r)
    (happrox : ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∃ g g₁ g₂ : ℕ → ℝ → ℝ,
      (∀ k, ∀ r ∈ Ioo r₀ 1, HasDerivAt (g k) (g₁ k r) r) ∧
      (∀ k, ∀ r ∈ Ioo r₀ 1, HasDerivAt (g₁ k) (g₂ k r) r) ∧
      (∀ k, ∀ r ∈ Ioo r₀ 1, g₂ k r + (n - 1) / r * g₁ k r ≤ 0) ∧
      ∀ r ∈ Ioo r₀ 1, Tendsto (fun k => g k r) atTop (𝓝 (f r))) : ¬ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  intro hlim
  have hs0 : 1 / (2 - n) < 0 := one_div_neg.2 (by linarith)
  have hconc : ConcaveOn ℝ (Ioi 1) fun τ : ℝ => f (τ ^ (1 / (2 - n))) := by
    refine concaveOn_Ioi_of_Ioo fun T hT => ⟨convex_Ioo 1 T, fun x hx y hy a b ha hb hab => ?_⟩
    have hT0 : 0 < T := one_pos.trans hT
    obtain ⟨g, g₁, g₂, hg, hg₁, hode, hg0⟩ := happrox (T ^ (1 / (2 - n)))
      ⟨Real.rpow_pos_of_pos hT0 _, Real.rpow_lt_one_of_one_lt_of_neg hT hs0⟩
    have hmem : ∀ τ ∈ Ioo 1 T, τ ^ (1 / (2 - n)) ∈ Ioo (T ^ (1 / (2 - n))) 1 := fun τ hτ =>
      ⟨Real.rpow_lt_rpow_of_neg (one_pos.trans hτ.1) hτ.2 hs0, Real.rpow_lt_one_of_one_lt_of_neg hτ.1 hs0⟩
    have hxy : a • x + b • y ∈ Ioo 1 T := convex_Ioo 1 T hx hy ha hb hab
    refine le_of_tendsto_of_tendsto' (((hg0 _ (hmem x hx)).const_smul a).add
      ((hg0 _ (hmem y hy)).const_smul b)) (hg0 _ (hmem _ hxy)) fun k => ?_
    exact (concaveOn_radial_Ioo hn (hg k) (hg₁ k) (hode k)).2 hx hy ha hb hab
  refine not_tendsto_zero_of_concaveOn hconc (fun τ hτ => hpos _ ⟨Real.rpow_pos_of_pos (one_pos.trans hτ) _,
    Real.rpow_lt_one_of_one_lt_of_neg hτ hs0⟩) (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · simpa using tendsto_rpow_neg_atTop (neg_pos.2 hs0)
  · filter_upwards [eventually_gt_atTop 0] with τ hτ using Real.rpow_pos_of_pos hτ _

/-- **Radial contradiction** (Step 4 of the proof of Theorem 2.1).  No positive function on
`(0, 1)` satisfies `f'' + (n - 1) / r * f' ≤ 0` and tends to zero at the origin, when `n > 2`. -/
theorem no_positive_radial_supersolution {n : ℝ} (hn : 2 < n) {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f₁ r) r)
    (hf₁ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f₁ (f₂ r) r)
    (hode : ∀ r ∈ Ioo (0 : ℝ) 1, f₂ r + (n - 1) / r * f₁ r ≤ 0)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) : ¬ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  exact not_tendsto_of_limits hn hpos fun r₀ hr₀ =>
    ⟨fun _ => f, fun _ => f₁, fun _ => f₂, fun _ r hr => hf r ⟨hr₀.1.trans hr.1, hr.2⟩,
      fun _ r hr => hf₁ r ⟨hr₀.1.trans hr.1, hr.2⟩, fun _ r hr => hode r ⟨hr₀.1.trans hr.1, hr.2⟩,
      fun r _ => tendsto_const_nhds⟩

end FreeBoundaryYau
