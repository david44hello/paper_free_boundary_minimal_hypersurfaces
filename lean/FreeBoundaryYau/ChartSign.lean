-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.OrientedSide
public import FreeBoundaryYau.ParityConvex
public import FreeBoundaryYau.ChartLipschitz
public import FreeBoundaryYau.VolumeFinite

/-!
# A sign that changes exactly across a hypersurface with a small singular set
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

section Geometry

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

private lemma chartSign_transverse (L : Euc n →L[ℝ] Euc (n + 1)) :
    ∃ e : Euc (n + 1), ∀ p, L p ≠ e := by
  by_contra h
  have hsurj : Function.Surjective L.toLinearMap := by
    intro e
    by_contra he
    exact h ⟨e, fun p hp => he ⟨p, hp⟩⟩
  have hdim := LinearMap.finrank_range_le L.toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  have hle : n + 1 ≤ n := by
    simpa [Euc, finrank_euclideanSpace] using hdim
  exact Nat.not_succ_le_self n hle

private lemma chartSign_continuousOn (x : M) :
    ContinuousOn (chartInv (n := n) x) (extChartAt (𝓡∂ (n + 1)) x).target := by
  unfold chartInv
  apply continuousOn_extChartAt_symm

private lemma chartSign_halfBall (x : M) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (halfBall (n := n) x r) ∧ (halfBall (n := n) x r).Nonempty ∧
      IsOpen (halfBall (n := n) x r) := by
  let p := extChartAt (𝓡∂ (n + 1)) x x
  have hconv : Convex ℝ {z : Euc (n + 1) | 0 < z 0} := by
    intro u hu v hv a b ha hb hab
    change 0 < u 0 at hu
    change 0 < v 0 at hv
    change 0 < a * u 0 + b * v 0
    rcases ha.eq_or_lt with ha0 | ha'
    · rw [← ha0, zero_add] at hab
      rw [← ha0, zero_mul, zero_add, hab, one_mul]
      exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)
  have hcoord : Continuous (fun z : Euc (n + 1) => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
  refine ⟨(convex_ball p r).inter hconv, ?_,
    isOpen_ball.inter (isOpen_lt continuous_const hcoord)⟩
  have hp : 0 ≤ p 0 :=
    boundaryCoord_nonneg (n := n) x (y := x) (by apply mem_extChartAt_source)
  let e : Euc (n + 1) := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hn : ∀ᶠ w in 𝓝 p, w ∈ ball p r := ball_mem_nhds p hr
  have hb := (tendsto_add_smul_nhdsGT p e).eventually hn
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht0, htb⟩ := (ht.and hb).exists
  refine ⟨p + t • e, htb, ?_⟩
  change 0 < p 0 + t * e 0
  rw [he, mul_one]
  exact add_pos_of_nonneg_of_pos hp ht0

private lemma chartSign_open_diff {x : M} {C : Set (Euc (n + 1))} {A : Set M}
    (hC : IsOpen C) (hCt : C ⊆ (extChartAt (𝓡∂ (n + 1)) x).target)
    (hA : IsClosed A) :
    IsOpen (C \ chartSet x A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : ContinuousAt (chartInv (n := n) x) z :=
    (chartSign_continuousOn (n := n) x).continuousAt
      (mem_of_superset (hC.mem_nhds hz.1) hCt)
  have hzA : chartInv x z ∈ Aᶜ := by
    intro ha
    exact hz.2 ⟨hCt hz.1, ha⟩
  have hpre : chartInv (n := n) x ⁻¹' Aᶜ ∈ 𝓝 z :=
    hc.preimage_mem_nhds (hA.isOpen_compl.mem_nhds hzA)
  refine mem_of_superset (inter_mem (hC.mem_nhds hz.1) hpre) ?_
  intro w hw
  exact ⟨hw.1, fun h => hw.2 h.2⟩

private lemma chartSign_null [MeasurableSpace M] [BorelSpace M]
    {x : M} {A t : Set M} {C : Set (Euc (n + 1))} {K : NNReal} {d : ℝ}
    (hd : 0 ≤ d) (hA : μH[d] A = 0)
    (hL : LipschitzOnWith K (extChartAt (𝓡∂ (n + 1)) x) t)
    (ht : ∀ z ∈ C, chartInv x z ∈ t) :
    μH[d] (chartSet x A ∩ C) = 0 := by
  have hsub : chartSet x A ∩ C ⊆ (extChartAt (𝓡∂ (n + 1)) x) '' (A ∩ t) := by
    intro z hz
    exact ⟨chartInv x z, ⟨hz.1.2, ht z hz.2⟩,
      (extChartAt (𝓡∂ (n + 1)) x).right_inv hz.1.1⟩
  refine measure_mono_null hsub ?_
  have hAt : μH[d] (A ∩ t) = 0 := measure_mono_null inter_subset_left hA
  have hL' : LipschitzOnWith K (extChartAt (𝓡∂ (n + 1)) x) (A ∩ t) :=
    hL.mono inter_subset_right
  have hle := hL'.hausdorffMeasure_image_le hd
  simpa [hAt] using hle

end Geometry

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

set_option backward.isDefEq.respectTransparency false in
private lemma chartSign_radius (x : M) {t : Set M} (ht : t ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧
      ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ {z | 0 ≤ z 0} ⊆
        (extChartAt (𝓡∂ (n + 1)) x).target ∧
      ∀ z ∈ halfBall (n := n) x r, chartInv x z ∈ t := by
  let φ := extChartAt (𝓡∂ (n + 1)) x
  obtain ⟨_, R, hR, hRsub, _⟩ :=
    exists_lipschitzOnWith_extChartAt_symm (n := n) x
  rw [range_modelWithCornersEuclideanHalfSpace] at hRsub
  have hx : x ∈ φ.source := by
    dsimp only [φ]
    apply mem_extChartAt_source
  have ht' : t ∈ 𝓝 (chartInv (n := n) x (φ x)) := by
    change t ∈ 𝓝 (φ.symm (φ x))
    rwa [φ.left_inv hx]
  have hpre : chartInv (n := n) x ⁻¹' t ∈ 𝓝[φ.target] (φ x) :=
    ((chartSign_continuousOn (n := n) x) (φ x) (φ.map_source hx)).tendsto ht'
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  have hsub : ball (φ x) (min R δ) ∩ {z | 0 ≤ z 0} ⊆ φ.target := by
    intro z hz
    exact hRsub ⟨ball_subset_ball (min_le_left R δ) hz.1, hz.2⟩
  refine ⟨min R δ, lt_min hR hδ, hsub, ?_⟩
  intro z hz
  have hzpos : 0 < z 0 := hz.2
  have hznonneg : 0 ≤ z 0 := hzpos.le
  exact hδsub ⟨ball_subset_ball (min_le_right R δ) hz.1,
    hsub ⟨hz.1, hznonneg⟩⟩

set_option backward.isDefEq.respectTransparency false in
private lemma chartSign_box [NeZero n] {S : Set M} {x : M} {z : Euc (n + 1)}
    (hz0 : 0 < z 0) (hzns : z ∉ chartSet x (sing n S)) (hzS : z ∈ chartSet x S)
    (N : Set (Euc (n + 1))) (hN : N ∈ 𝓝 z) :
    ∃ Q P R, IsBox (chartSet x S) Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧
      z ∈ Q ∧ Q ⊆ N := by
  let φ := extChartAt (𝓡∂ (n + 1)) x
  let q := chartInv x z
  have hq : q ∈ φ.source := φ.map_target hzS.1
  have heq : φ q = z := φ.right_inv hzS.1
  have hreg : q ∈ reg n S := by
    by_contra h
    exact hzns ⟨hzS.1, hzS.2, h⟩
  have hi : IsInteriorSheet n S q := by
    change q ∈ regInterior n S ∨ q ∈ regBoundary n S at hreg
    rcases hreg with h | h
    · exact h.2.1
    · obtain ⟨F, B, W, _, hB, _, hF, _, _, _, _, hbd⟩ := h.2.1
      have hbq : q ∈ (𝓡∂ (n + 1)).boundary M := by
        rw [← hF]
        exact hbd 0 hB rfl
      have hzero : (φ q) 0 = 0 :=
        (mem_boundary_iff (n := n) (x := x) (z := q) hq).mp hbq
      rw [heq] at hzero
      exact (ne_of_gt hz0 hzero).elim
  obtain ⟨G, hG⟩ := IsInteriorSheet.exists_param (x := x) hq hi
  obtain ⟨e, he⟩ := chartSign_transverse (fderiv ℝ G 0)
  have hN' : N ∈ 𝓝 (φ q) := by rwa [heq]
  obtain ⟨f, Q, hQ, hqQ, hQN, hd, hzero, hpos, _, _, hleft, hright⟩ :=
    hG.exists_side he (V₀ := univ) univ_mem hN'
  have hc : ContinuousOn f Q :=
    fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hd' : ∀ y ∈ Q, DifferentiableAt ℝ f y :=
    fun y hy => (hd y hy).differentiableAt (by simp)
  have hzQ : z ∈ Q := by
    rw [← heq]
    exact hqQ
  exact ⟨Q, Q ∩ {w | 0 < f w}, Q ∩ {w | f w < 0},
    isBox_of_fderiv hQ hc hd' hzero e hpos, hleft, hright, hzQ, hQN⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a small half ball around every point there is a sign that changes exactly across the regular part of the closed set `S`, if the
singular set has `(n - 1)`-dimensional measure zero. -/
theorem exists_isChartSign [NeZero n] {S : Set M} (hS : IsClosed S) (hsing : μH[(n : ℝ) - 1] (sing n S) = 0) (x : M) :
    ∃ (r : ℝ) (s : Euc (n + 1) → ℤˣ), IsChartSign S (sing n S) x r s := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  obtain ⟨K, t, ht, hL⟩ := exists_lipschitzOnWith_extChartAt (n := n) x
  obtain ⟨r, hr, hsub, htC⟩ := chartSign_radius (n := n) x ht
  let C := halfBall (n := n) x r
  let Z := chartSet (n := n) x (sing n S) ∩ C
  obtain ⟨hC, hCne, hCo⟩ := chartSign_halfBall (n := n) x hr
  have hCt : C ⊆ (extChartAt (𝓡∂ (n + 1)) x).target := by
    intro z hz
    have hzpos : 0 < z 0 := hz.2
    have hznonneg : 0 ≤ z 0 := hzpos.le
    exact hsub ⟨hz.1, hznonneg⟩
  have hZ : μH[(n : ℝ) - 1] Z = 0 :=
    chartSign_null (x := x) (C := C) hd hsing hL htC
  have hdiff : C \ Z = C \ chartSet x (sing n S) := by
    apply Set.Subset.antisymm
    · intro z hz
      exact ⟨hz.1, fun h => hz.2 ⟨h, hz.1⟩⟩
    · intro z hz
      exact ⟨hz.1, fun h => hz.2 h.1⟩
  have hCZ : IsOpen (C \ Z) := by
    rw [hdiff]
    exact chartSign_open_diff hCo hCt (isClosed_sing n hS)
  have hT : IsOpen ((C \ Z) \ chartSet x S) :=
    chartSign_open_diff hCZ (fun _ h => hCt h.1) hS
  have hbox : ∀ z ∈ C \ Z, z ∈ chartSet x S → ∀ N ∈ 𝓝 z,
      ∃ Q P R, IsBox (chartSet x S) Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧
        z ∈ Q ∧ Q ⊆ N := by
    intro z hz hzS N hN
    have hzns : z ∉ chartSet x (sing n S) :=
      fun h => hz.2 ⟨h, hz.1⟩
    exact chartSign_box (n := n) (x := x) (S := S) hz.1.2 hzns hzS N hN
  obtain ⟨s, hs₁, hs₂⟩ :=
    exists_parity_convex (C := C) (Z := Z) (T := chartSet x S)
      hn hC hCne hCo hZ hCZ hT hbox
  rw [hdiff] at hs₁ hs₂
  exact ⟨r, s, hr, hsub, hs₁, hs₂⟩

/-- A small half ball around `x` whose image lies in a given neighborhood of `x`.  A set of `(n - 1)`-dimensional measure zero has
measure zero there in the chart, too. -/
theorem exists_good_halfBall (hn : 1 ≤ n) {A O : Set M} (hnull : μH[(n : ℝ) - 1] A = 0) {x : M} (hO : O ∈ 𝓝 x) :
    ∃ r > 0, halfBall (n := n) x r ⊆ (extChartAt (𝓡∂ (n + 1)) x).target ∧
      (∀ z ∈ halfBall (n := n) x r, chartInv x z ∈ O) ∧ Convex ℝ (halfBall (n := n) x r) ∧
      (halfBall (n := n) x r).Nonempty ∧ IsOpen (halfBall (n := n) x r) ∧
      μH[(n : ℝ) - 1] (chartSet x A ∩ halfBall (n := n) x r) = 0 := by
  obtain ⟨K, t, ht, hK⟩ := exists_lipschitzOnWith_extChartAt (n := n) x
  obtain ⟨r, hr, hsub, hmem⟩ := chartSign_radius (n := n) x (inter_mem hO ht)
  obtain ⟨h1, h2, h3⟩ := chartSign_halfBall (n := n) x hr
  refine ⟨r, hr, fun z hz => hsub ⟨hz.1, le_of_lt (show 0 < z 0 from hz.2)⟩, fun z hz => (hmem z hz).1, h1, h2, h3,
    chartSign_null ?_ hnull hK fun z hz => (hmem z hz).2⟩
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end FreeBoundaryYau
