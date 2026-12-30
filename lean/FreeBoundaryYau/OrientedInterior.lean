-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.OrientedSide

/-!
# The unit normal to the positive side near a point of the regular interior
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The opposite field is a unit normal too. -/
theorem IsUnitNormalOn.neg {S T W : Set M} {ν : Field n M} (h : IsUnitNormalOn ν S T W) :
    IsUnitNormalOn (fun y => -ν y) S T W where
  smooth := h.smooth.neg_section
  norm_eq := fun x hx => by rw [norm_neg, h.norm_eq x hx]
  normal := fun x hx v hv => by rw [inner_neg_left, h.normal x hx v hv, neg_zero]

/-- A linear map from `ℝⁿ` to `ℝⁿ⁺¹` is not onto. -/
theorem exists_not_mem_range (L : Euc n →L[ℝ] Euc (n + 1)) : ∃ e, ∀ p, L p ≠ e := by
  by_contra h
  push Not at h
  have h1 : LinearMap.range (L : Euc n →ₗ[ℝ] Euc (n + 1)) = ⊤ := LinearMap.range_eq_top.2 h
  have h2 := LinearMap.finrank_range_le (L : Euc n →ₗ[ℝ] Euc (n + 1))
  rw [h1, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h2
  omega

theorem isOpen_halfBall (x : M) (r : ℝ) : IsOpen (halfBall (n := n) x r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

/-- A transverse direction whose side lies in the half ball. -/
theorem SheetParam.exists_transverse {S : Set M} {x q : M} {r : ℝ} {G : Euc n → Euc (n + 1)} (hG : SheetParam S x q G)
    (hsrc : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source) (hsheet : IsInteriorSheet n S q)
    (hball : extChartAt (𝓡∂ (n + 1)) x q ∈ ball (extChartAt (𝓡∂ (n + 1)) x x) r) :
    ∃ e : Euc (n + 1), (∀ p, fderiv ℝ G 0 p ≠ e) ∧ ∃ N ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x q), ∃ V ∈ 𝓝 (0 : Euc n),
      (0 < e 0 ∨ ∀ z ∈ N, 0 < z 0) ∧ ∀ z ∈ N, ∀ p ∈ V, ∀ t : ℝ, 0 < t → z = G p + t • e → z ∈ halfBall x r := by
  have hrange : ∀ z ∈ (extChartAt (𝓡∂ (n + 1)) x).target, 0 ≤ z 0 := fun z hz => by
    have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x hz
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  rcases (hrange _ ((extChartAt (𝓡∂ (n + 1)) x).map_source hsrc)).lt_or_eq with h0 | h0
  · obtain ⟨e, he⟩ := exists_not_mem_range (fderiv ℝ G 0)
    exact ⟨e, he, halfBall x r, (isOpen_halfBall x r).mem_nhds ⟨hball, h0⟩, univ, univ_mem,
      Or.inr fun z hz => hz.2, fun z hz _ _ _ _ _ => hz⟩
  · refine ⟨EuclideanSpace.single 0 1, fun p hp => ?_, _, isOpen_ball.mem_nhds hball,
      {p | G p ∈ chartSet x S}, hG.mem, Or.inl (by simp), fun z hz p hp t ht hzt => ⟨hz, ?_⟩⟩
    · have h1 := hG.tangent.self_of_nhds
      have hd : HasFDerivAt (fun y => (G y) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp (fderiv ℝ G 0)) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp 0
          (hG.contDiff.differentiableAt (by simp)).hasFDerivAt
      have hmin : IsLocalMin (fun y => (G y) 0) 0 := by
        filter_upwards [hG.mem] with y hy
        simp only [hG.zero, ← h0]
        exact hrange _ hy.1
      have h2 : (fderiv ℝ G 0 p) 0 = 0 := congrArg (fun T => T p) (hmin.hasFDerivAt_eq_zero hd)
      rw [hp] at h2
      simp at h2
    · have h1 : 0 ≤ (G p) 0 := hrange _ hp.1
      have h2 : z 0 = (G p) 0 + t := by rw [hzt]; simp
      change 0 < z 0
      linarith

/-- Near a point of the regular interior there is a continuous unit normal that points to the side `s = 1`. -/
theorem IsChartSign.exists_oriented [NeZero n] {S : Set M} {x : M} {r : ℝ} {s : Euc (n + 1) → ℤˣ}
    (h : IsChartSign S (sing n S) x r s) {q₀ : M} (hq₀ : q₀ ∈ regInterior n S)
    (hsrc : q₀ ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (hball : extChartAt (𝓡∂ (n + 1)) x q₀ ∈ ball (extChartAt (𝓡∂ (n + 1)) x x) r) :
    ∃ (V : Set M) (ν : Field n M), q₀ ∈ V ∧ IsOriented S x s V ν := by
  obtain ⟨-, hsheet, W₀, ν₀, hW₀, hqW₀, hν₀, hH⟩ := id hq₀
  obtain ⟨G, hG⟩ := hsheet.exists_param hsrc
  obtain ⟨e, he, N, hN, V₀, hV₀, he0, hside⟩ := hG.exists_transverse hsrc hsheet hball
  obtain ⟨f, Q, hQ, hzQ, hQN, hsm, hT, hde, hrep, htan, hconn, -⟩ := hG.exists_side he hV₀ hN
  obtain ⟨ε, hε1, hε2⟩ := exists_sign_of_side (isOpen_halfBall x r)
        (show chartSet x (sing n S) ∩ halfBall x r ⊆ chartSet x S from fun z hz => ⟨hz.1.1, hz.1.2.1⟩) h.const h.change hQ hsm hT hde hconn
    (fun z hz hz0 => by
      obtain ⟨p, hp, hzp⟩ := hrep z hz
      exact hside z (hQN hz) p hp _ hz0 hzp)
  -- the derivative of `f` vanishes on the tangent planes
  have htan' : ∀ q ∈ S, q ∈ (extChartAt (𝓡∂ (n + 1)) x).source → extChartAt (𝓡∂ (n + 1)) x q ∈ Q →
      ∀ v ∈ tangentPlane n S q, fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x q) (chartVec x q v) = 0 := by
    intro q hqS hqs hqQ
    have h2 : chartInv x (extChartAt (𝓡∂ (n + 1)) x q) = q := (extChartAt (𝓡∂ (n + 1)) x).left_inv hqs
    have h1 := htan _ hqQ ⟨(extChartAt (𝓡∂ (n + 1)) x).map_source hqs, by rw [h2]; exact hqS⟩
    rw [h2] at h1
    exact h1
  -- the unit normal with the right sign at `q₀`
  obtain ⟨ν, hν, hD⟩ : ∃ ν : Field n M, IsUnitNormalOn ν S (S ∩ W₀) W₀ ∧
      0 < ((ε : ℤ) : ℝ) * fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x q₀) (chartVec x q₀ (ν q₀)) := by
    have h1 : fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x q₀) (chartVec x q₀ (ν₀ q₀)) ≠ 0 := by
      intro h1
      obtain ⟨w, hw⟩ := (chartVec_bijective hsrc).2 e
      have h2 := chart_functional_eq hq₀ (hν₀.norm_eq q₀ ⟨hq₀.1, hqW₀⟩) (hν₀.normal q₀ ⟨hq₀.1, hqW₀⟩) _
        (htan' q₀ hq₀.1 hsrc hzQ) w
      rw [hw, h1, mul_zero] at h2
      exact (hde _ hzQ).ne' h2
    have h2 : ((ε : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rcases lt_or_gt_of_ne (mul_ne_zero h2 h1) with h3 | h3
    · refine ⟨_, hν₀.neg, ?_⟩
      rw [chartVec_neg, map_neg]
      linarith
    · exact ⟨ν₀, hν₀, h3⟩
  have hνc : ∀ q ∈ W₀, ContinuousAt (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q := fun q hq =>
    (hν.smooth.contMDiffAt (hW₀.mem_nhds hq)).continuousAt
  have hφc : ContinuousAt (extChartAt (𝓡∂ (n + 1)) x) q₀ :=
    (continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds hsrc)
  have hDc : ∀ᶠ y in 𝓝 q₀,
      0 < ((ε : ℤ) : ℝ) * fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x y) (chartVec x y (ν y)) := by
    have h1 : ContDiffOn ℝ 1 f Q := fun z hz => (hsm z hz).contDiffWithinAt
    have h2 : ContinuousAt (fderiv ℝ f) (extChartAt (𝓡∂ (n + 1)) x q₀) :=
      (h1.continuousOn_fderiv_of_isOpen hQ (by simp)).continuousAt (hQ.mem_nhds hzQ)
    have h3 : ContinuousAt (fun y => fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x y)) q₀ :=
      ContinuousAt.comp (g := fderiv ℝ f) h2 hφc
    exact (continuousAt_const.mul (h3.clm_apply (continuousAt_chartVec hsrc (hνc q₀ hqW₀)))).eventually
      (lt_mem_nhds hD)
  obtain ⟨V₁, hV₁, hqV₁, hVS⟩ := hsheet.eventually
  have hev : ∀ᶠ y in 𝓝 q₀, 0 < ((ε : ℤ) : ℝ) * fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x y) (chartVec x y (ν y)) ∧
      extChartAt (𝓡∂ (n + 1)) x y ∈ Q ∧ extChartAt (𝓡∂ (n + 1)) x y ∈ ball (extChartAt (𝓡∂ (n + 1)) x x) r ∧
      y ∈ (extChartAt (𝓡∂ (n + 1)) x).source ∧ y ∈ W₀ ∧ y ∈ V₁ := by
    filter_upwards [hDc, hφc.eventually (hQ.mem_nhds hzQ), hφc.eventually (isOpen_ball.mem_nhds hball),
      (isOpen_extChartAt_source x).mem_nhds hsrc, hW₀.mem_nhds hqW₀, hV₁.mem_nhds hqV₁] with y h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨V, hV, hVo, hqV⟩ := _root_.eventually_nhds_iff.1 hev
  have hreg : ∀ q ∈ S ∩ V, q ∈ regInterior n S := fun q hq => by
    obtain ⟨-, -, -, -, h1, h2⟩ := hV q hq.2
    exact ⟨hq.1, hVS q ⟨hq.1, h2⟩, W₀, ν₀, hW₀, h1, hν₀, hH⟩
  refine ⟨V, ν, hqV, hVo, fun q hq => (hV q hq).2.2.2.1, fun q hq => Or.inl (hreg q hq),
    fun q hq => hνc q (hV q hq.2).2.2.2.2.1, fun q hq => hν.norm_eq q ⟨hq.1, (hV q hq.2).2.2.2.2.1⟩,
    fun q hq => hν.normal q ⟨hq.1, (hV q hq.2).2.2.2.2.1⟩, fun q hq _ => ?_⟩
  obtain ⟨hDq, hqQ, hqb, hqs, hqW, -⟩ := hV q hq.2
  have hqr := hreg q hq
  have hqT : extChartAt (𝓡∂ (n + 1)) x q ∈ chartSet x S :=
    ⟨(extChartAt (𝓡∂ (n + 1)) x).map_source hqs, by
      have h2 : chartInv x (extChartAt (𝓡∂ (n + 1)) x q) = q := (extChartAt (𝓡∂ (n + 1)) x).left_inv hqs
      rw [h2]; exact hq.1⟩
  have hqC : 0 < (extChartAt (𝓡∂ (n + 1)) x q) 0 →
      extChartAt (𝓡∂ (n + 1)) x q ∈ halfBall x r \ chartSet x (sing n S) := fun h0 => ⟨⟨hqb, h0⟩, fun h1 => by
    have h2 : chartInv x (extChartAt (𝓡∂ (n + 1)) x q) = q := (extChartAt (𝓡∂ (n + 1)) x).left_inv hqs
    have h3 := h1.2
    rw [h2] at h3
    exact h3.2 (Or.inl hqr)⟩
  set D := fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x q) (chartVec x q (ν q)) with hDdef
  -- at a touching point the normal leads inside exactly if it leads to the positive side of `f`
  have htouch : ¬ 0 < (extChartAt (𝓡∂ (n + 1)) x q) 0 → 0 < (chartVec x q (ν q)) 0 * D := by
    intro h0
    have hnn : 0 ≤ (extChartAt (𝓡∂ (n + 1)) x q) 0 := by
      have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x hqT.1
      rw [range_modelWithCornersEuclideanHalfSpace] at h1
      exact h1
    have h0' : (extChartAt (𝓡∂ (n + 1)) x q) 0 = 0 := le_antisymm (not_lt.1 h0) hnn
    have he1 : 0 < e 0 := he0.resolve_right fun h1 => h0 (h1 _ (hQN hqQ))
    obtain ⟨w, hw⟩ := (chartVec_bijective hqs).2 e
    have h2 := chart_functional_eq hqr (hν.norm_eq q ⟨hq.1, hqW⟩) (hν.normal q ⟨hq.1, hqW⟩) _
      (htan' q hq.1 hqs hqQ) w
    have h3 : (chartVec x q w) 0 = inner ℝ (ν q) w * (chartVec x q (ν q)) 0 :=
      chart_functional_eq hqr (hν.norm_eq q ⟨hq.1, hqW⟩) (hν.normal q ⟨hq.1, hqW⟩)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (fun a ha => hqr.2.1.chartVec_zero hqs h0' ha) w
    rw [hw] at h2 h3
    have h4 := hde _ hqQ
    rw [h2] at h4
    rw [h3] at he1
    have h5 := mul_pos h4 he1
    have h6 : (inner ℝ (ν q) w * D) * (inner ℝ (ν q) w * (chartVec x q (ν q)) 0) =
        inner ℝ (ν q) w ^ 2 * ((chartVec x q (ν q)) 0 * D) := by ring
    rw [h6] at h5
    exact pos_of_mul_pos_right h5 (sq_nonneg _)
  have hneg : fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x q) (chartVec x q (-ν q)) = -D := by
    rw [chartVec_neg, map_neg]
  have hneg0 : (chartVec x q (-ν q)) 0 = -(chartVec x q (ν q)) 0 := by rw [chartVec_neg]; rfl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hD1 : 0 < D := by simpa using hDq
    refine ⟨fun _ => hε1 _ hqQ hqT _ hD1, fun hin => ?_⟩
    by_cases h0 : 0 < (extChartAt (𝓡∂ (n + 1)) x q) 0
    · exact hε2 _ hqQ hqT (hqC h0) _ (by rw [hneg]; linarith)
    · have h1 := hin.resolve_left h0
      rw [hneg0] at h1
      exact absurd (pos_of_mul_pos_left (htouch h0) hD1.le) (by linarith)
  · have hD1 : D < 0 := by
      have h1 : 0 < -D := by simpa using hDq
      linarith
    refine ⟨fun hin => ?_, fun _ => hε1 _ hqQ hqT _ (by rw [hneg]; linarith)⟩
    by_cases h0 : 0 < (extChartAt (𝓡∂ (n + 1)) x q) 0
    · have h1 := hε2 _ hqQ hqT (hqC h0) _ hD1
      rwa [neg_neg] at h1
    · have h1 := hin.resolve_left h0
      have h2 := mul_neg_of_pos_of_neg h1 hD1
      exact absurd (htouch h0) (by linarith)

end FreeBoundaryYau
