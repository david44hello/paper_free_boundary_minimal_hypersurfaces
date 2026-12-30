-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.SmoothTouch
public import FreeBoundaryYau.Potential
public import FreeBoundaryYau.ChartLipschitz
public import FreeBoundaryYau.Cover
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# No touching point where the boundary is strictly mean convex

At a point `x` of the wall `S` on `∂M`, away from the free boundary, all points of `S ∩ ∂M` near `x`
are singular.  They form a set of dimension at most `n - 7`.  A potential that is large near this set
and small elsewhere makes the test field of the strict maximum principle vanish near `S ∩ ∂M`.  After
a cutoff the field is tangent to `∂M`, so the free-boundary stationarity of `S` applies to it.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
theorem divAlong_congr {X Y : Field n M} {y : M} (hX : FieldSmoothAt ∞ X y)
    (h : ∀ᶠ z in 𝓝 y, X z = Y z) (Q : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) y)) :
    divAlong X y Q = divAlong Y y Q := by
  unfold divAlong
  exact Finset.sum_congr rfl fun i _ => by rw [nabla_congr hX h]

/-- Free-boundary stationarity applies to every smooth field that vanishes near `S ∩ ∂M`. -/
theorem integral_eq_zero_of_eventually [CompactSpace M] {S : Set M} (hS : IsClosed S)
    (hst : IsFreeBoundaryStationary n S) {X : Field n M} (hX : ∀ y, FieldSmoothAt ∞ X y)
    (h0 : ∀ y ∈ S, y ∈ (𝓡∂ (n + 1)).boundary M → ∀ᶠ z in 𝓝 y, X z = 0) :
    ∫ y in reg n S, divAlong X y (tangentPlane n S y) ∂μHE[n] = 0 := by
  set A : Set M := S ∩ closure {y | X y ≠ 0} with hA
  have hAc : IsClosed A := hS.inter isClosed_closure
  have hBc : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hdisj : Disjoint ((𝓡∂ (n + 1)).boundary M) A := by
    refine disjoint_left.2 fun y hyB hyA => ?_
    obtain ⟨z, hz, hz0⟩ := ((mem_closure_iff_frequently.1 hyA.2).and_eventually
      (h0 y hyA.1 hyB)).exists
    exact hz hz0
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡∂ (n + 1)) hBc hAc hdisj
  set Y : Field n M := fun y => θ y • X y with hY
  have hYsm : ∀ y, FieldSmoothAt ∞ Y y := fun y => FieldSmoothAt.smul (θ.contMDiff y) (hX y)
  have hstat := hst Y (fun y _ => ((hYsm y).of_le (by simp)).contMDiffWithinAt) (by
    intro y hy
    have h1 : θ y = 0 := hθ0.self_of_nhdsSet y hy
    change normalCoord (θ y • X y) = 0
    rw [h1, zero_smul]
    rfl)
  have hregm : MeasurableSet (reg n S) := by
    rw [reg_eq_diff]
    exact hS.measurableSet.diff (isClosed_sing n hS).measurableSet
  rw [← hstat]
  refine setIntegral_congr_fun hregm fun y hy => divAlong_congr (hX y) ?_ _
  have hyS := reg_subset S hy
  by_cases hyc : y ∈ closure {y | X y ≠ 0}
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hθ1 y ⟨hyS, hyc⟩] with z hz
    simp only [hY, hz, one_smul]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyc] with z hz
    have h1 : X z = 0 := by
      by_contra h
      exact hz (subset_closure h)
    simp only [hY, h1, smul_zero]

omit [NeZero n] [MeasurableSpace M] [BorelSpace M] in
/-- The coordinates that belong to an orthonormal frame at `x` do not increase dimensions near
`x`. -/
theorem exists_dimH_image_coord_le [IsRiemannianManifold (𝓡∂ (n + 1)) M] {x : M}
    (e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x) :
    ∃ t ∈ 𝓝 x, ∀ K ⊆ t, dimH (coord e '' K) ≤ dimH K := by
  obtain ⟨C, t, ht, hC⟩ := exists_lipschitzOnWith_extChartAt (n := n) x
  refine ⟨t, ht, fun K hK => ?_⟩
  exact ((frameMap e).lipschitzWith.comp_lipschitzOnWith (hC.mono hK)).dimH_image_le

/-- **No touching point at a strictly mean convex boundary.** -/
theorem notMem_boundary_of_notMem_freeBoundary [CompactSpace M]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M] (hn : 7 ≤ n) (hconv : StrictlyMeanConvexBoundary n M)
    {S : Set M} (hS : IsWall n S) {x : M} (hxS : x ∈ S) (hxF : x ∉ freeBoundary n S) :
    x ∉ (𝓡∂ (n + 1)).boundary M := by
  intro hxb
  obtain ⟨U₁, -, Z, hU₁, hxU₁, hU₁src, -, -, hZsm, hgrad, hZ0, -, -, -, hneg⟩ :=
    exists_boundary_gradient hxb (hconv x hxb)
  have hFc : IsOpen (freeBoundary n S)ᶜ := isClosed_closure.isOpen_compl
  set U : Set M := U₁ ∩ (freeBoundary n S)ᶜ with hUdef
  have hU : IsOpen U := hU₁.inter hFc
  obtain ⟨V, e, ε, c, C, hV, hxV, hVU, hVsrc, hesm, heon, hε, hc, hC, hwt, hb⟩ :=
    exists_strict_function (w := boundaryCoord (n := n) x) hU ⟨hxU₁, hxF⟩
      (fun y hy => contMDiffAt_boundaryCoord (hU₁src hy.1)) (fun y hy => hZsm y hy.1)
      (fun y hy => hgrad y hy.1) hZ0 hneg
  set u : M → ℝ := fun z => boundaryCoord (n := n) x z - boundaryCoord (n := n) x x +
    ε * chartSq (n := n) x z with hu
  have hwx : boundaryCoord (n := n) x x = 0 := (mem_boundary_iff (mem_extChartAt_source x)).1 hxb
  have hux : u x = 0 := by simp [hu, chartSq_self]
  have hu_ge : ∀ y ∈ V, ε * chartSq (n := n) x y ≤ u y := fun y hy => by
    have h1 := boundaryCoord_nonneg (n := n) x (hVsrc hy)
    simp only [hu, hwx]
    linarith
  have hu0 : ∀ y ∈ V, 0 ≤ u y := fun y hy =>
    (mul_nonneg hε.le (chartSq_nonneg x y)).trans (hu_ge y hy)
  -- coordinates that are orthonormal at `x`
  set ψ : M → Euc (n + 1) := coord fun i => e i x with hψdef
  have hψ : ∀ i, ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y := fun i y hy =>
    contMDiffAt_coord _ (hVsrc hy) i
  have hψx : ∀ i j, mvfderiv (𝓡∂ (n + 1)) (fun z => ψ z i) x (e j x) = if i = j then 1 else 0 :=
    fun i j => (mvfderiv_coord _ i (e j x)).trans (orthonormal_iff_ite.1 (heon x hxV) i j)
  obtain ⟨ρ, hρ, hbd⟩ := exists_sqDist_bounds (by omega) hV hxV hesm heon hψ hψx
  obtain ⟨tL, htL, hdimL⟩ := exists_dimH_image_coord_le (n := n) fun i => e i x
  -- a small neighborhood on which all bounds hold
  have hψcont : ∀ᶠ y in 𝓝 x, ∀ i, |ψ y i - ψ x i| < ρ / 2 := by
    refine eventually_all.2 fun i => ?_
    have h1 : ContinuousAt (fun z => ψ z i) x := (hψ i x hxV).continuousAt
    exact (h1.eventually (Metric.ball_mem_nhds (ψ x i) (half_pos hρ))).mono fun y hy => by
      rwa [Real.dist_eq] at hy
  obtain ⟨V', hV'sub, hV', hxV'⟩ := mem_nhds_iff.1
    (((hbd.and hψcont).and (eventually_mem_set.2 htL)).and (hV.mem_nhds hxV))
  have hV'V : V' ⊆ V := fun y hy => (hV'sub hy).2
  obtain ⟨f, O, m, hf, hf0, hfc, hfV, hO, hxO, hO1, hm, hmO⟩ :=
    exists_bump hV' hxV' (hV'V.trans hVsrc)
  have hOf : O ⊆ tsupport f := fun y hy => subset_tsupport f (by
    rw [Function.mem_support, hO1 y hy]; exact one_ne_zero)
  -- the touching points near `x` are singular
  set K : Set M := S ∩ (𝓡∂ (n + 1)).boundary M ∩ tsupport f with hK
  have hBc : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hKc : IsCompact K := ((hS.isClosed.inter hBc).inter (isClosed_tsupport f)).isCompact
  have hKV' : K ⊆ V' := fun y hy => hfV hy.2
  have hregV : ∀ y ∈ reg n S, y ∈ V' → y ∈ regInterior n S := by
    rintro y (hy | hy) hyV
    · exact hy
    · exact absurd (subset_closure hy) (hVU (hV'V hyV)).2
  have hKsing : K ⊆ sing n S := fun y hy => ⟨hy.1.1, fun hyr =>
    notMem_boundary_of_regInterior (hregV y hyr (hKV' hy)) (hconv y hy.1.2) hy.1.2⟩
  -- the exponent of the kernels
  set b : ℕ := (n - 5) / 2 with hbdef
  have hb1 : 2 * b + 5 ≤ n := by omega
  have hb2 : n - 7 < 2 * b := by omega
  have hψK : IsCompact (ψ '' K) := by
    refine hKc.image_of_continuousOn fun y hy => ContinuousAt.continuousWithinAt ?_
    exact (frameMap fun i => e i x).continuous.continuousAt.comp
      (continuousAt_extChartAt' (hVsrc (hV'V (hKV' hy))))
  have hnull : μH[((2 * b : ℕ) : ℝ)] (ψ '' K) = 0 := by
    have h1 : dimH (ψ '' K) < ((2 * b : ℕ) : ℝ≥0∞) :=
      ((hdimL K fun y hy => (hV'sub (hKV' hy)).1.2).trans
        ((dimH_mono hKsing).trans hS.dim_sing)).trans_lt (by exact_mod_cast hb2)
    have h2 := hausdorffMeasure_of_dimH_lt (d := ((2 * b : ℕ) : ℝ≥0)) (by exact_mod_cast h1)
    rwa [NNReal.coe_natCast] at h2
  -- the height of the test function
  set s : ℝ := min (min (ε * m) (1 / (2 * C + 1))) (min ((1 / 2) ^ b / 2) (1 / (16 * C * b + 1)))
    with hsdef
  have hs : 0 < s := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ ε * m := (min_le_left _ _).trans (min_le_left _ _)
  have hs2 : s ≤ 1 / (2 * C + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hs3 : s ≤ (1 / 2) ^ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs4 : s ≤ 1 / (16 * C * b + 1) := (min_le_right _ _).trans (min_le_right _ _)
  -- a point of `S` near `x` that is not on the boundary
  obtain ⟨y₀, hy₀S, hy₀O, hy₀u, hy₀b⟩ : ∃ y₀ ∈ S, y₀ ∈ O ∧ u y₀ < s / 2 ∧
      y₀ ∉ (𝓡∂ (n + 1)).boundary M := by
    have h1 : ∀ᶠ y in 𝓝 x, u y < s / 2 :=
      (hwt x hxV).continuousAt.eventually (eventually_lt_nhds (by
        change u x < s / 2
        rw [hux]; positivity))
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 h1
    by_contra hcon
    push Not at hcon
    have h2 : S ∩ (N ∩ O) ⊆ sing n S := fun y hy =>
      hKsing ⟨⟨hy.1, hcon y hy.1 hy.2.2 (hN y hy.2.1)⟩, hOf hy.2.2⟩
    have h3 := hS.support x hxS (N ∩ O) (hNo.inter hO) ⟨hxN, hxO⟩
    exact absurd (measure_mono_null h2 (hS.null_sing hn)) h3.ne'
  have hy₀V' : y₀ ∈ V' := hfV (hOf hy₀O)
  -- its distance to the touching points in the coordinates
  obtain ⟨η, hη, hηK⟩ : ∃ η : ℝ, 0 < η ∧ ∀ ζ ∈ ψ '' K, η ≤ dist (ψ y₀) ζ := by
    have h1 : ψ y₀ ∉ ψ '' K := by
      rintro ⟨z, hz, hzy⟩
      have h2 := frameMap_injective (heon x hxV) hzy
      have h3 := (extChartAt (𝓡∂ (n + 1)) x).injOn (hVsrc (hV'V (hKV' hz)))
        (hVsrc (hV'V hy₀V')) h2
      exact hy₀b (h3 ▸ hz.1.2)
    obtain ⟨η, hη, h2⟩ := hψK.exists_forall_le' (f := fun ζ => dist (ψ y₀) ζ) (a := 0)
      (by fun_prop) (fun ζ hζ => dist_pos.2 fun h => h1 (h ▸ hζ))
    exact ⟨η, hη, h2⟩
  -- the cover
  obtain ⟨t, ξ, r, hξr, hcov, hsum⟩ := exists_finite_cover hψK (d := 2 * b) (by omega) hnull
    (δ := η ^ (2 * b) * (s / 2)) (by positivity)
  set σ : ℕ → ℝ := fun k => r k ^ 2 with hσdef
  have hσ : ∀ k ∈ t, 0 < σ k := fun k hk => pow_pos (hξr k hk).2 2
  set v : M → ℝ := potential ψ t ξ σ b with hv
  have hker0 : ∀ y, ∀ k ∈ t, 0 ≤ (σ k / (sqDist ψ (ξ k) y + σ k)) ^ b := fun y k hk => by
    have h1 := hσ k hk
    have h2 := sqDist_nonneg ψ (ξ k) y
    positivity
  have hv0 : ∀ y, 0 ≤ v y := fun y => Finset.sum_nonneg (hker0 y)
  -- the potential is small at `y₀`
  have hvy₀ : v y₀ < s / 2 := by
    have h1 : v y₀ ≤ (∑ k ∈ t, r k ^ (2 * b)) / η ^ (2 * b) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have h2 := hσ k hk
      have h3 : η ^ 2 ≤ sqDist ψ (ξ k) y₀ := by
        rw [sqDist_eq]
        exact pow_le_pow_left₀ hη.le (hηK _ (hξr k hk).1) 2
      have h4 : σ k / (sqDist ψ (ξ k) y₀ + σ k) ≤ r k ^ 2 / η ^ 2 := by
        simp only [hσdef] at h2 ⊢
        gcongr
        linarith
      have h5 := sqDist_nonneg ψ (ξ k) y₀
      refine (pow_le_pow_left₀ (div_nonneg h2.le (by positivity)) h4 b).trans (le_of_eq ?_)
      rw [div_pow, ← pow_mul, ← pow_mul]
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    linarith
  -- the potential is large at the touching points
  have hvK : ∀ y ∈ K, s < v y := by
    intro y hy
    obtain ⟨k, hk, hkb⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem ψ hy))
    have h2 := hσ k hk
    have h1 : (1 / 2 : ℝ) ^ b ≤ (σ k / (sqDist ψ (ξ k) y + σ k)) ^ b := by
      refine pow_le_pow_left₀ (by norm_num) ?_ b
      have h3 : sqDist ψ (ξ k) y ≤ σ k := by
        rw [sqDist_eq]
        exact pow_le_pow_left₀ dist_nonneg (Metric.mem_ball.1 hkb).le 2
      have h4 := sqDist_nonneg ψ (ξ k) y
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h5 : (1 / 2 : ℝ) ^ b ≤ v y := h1.trans (Finset.single_le_sum
      (f := fun k => (σ k / (sqDist ψ (ξ k) y + σ k)) ^ b) (hker0 y) hk)
    have h6 : (0 : ℝ) < (1 / 2) ^ b := by positivity
    linarith
  -- the test field
  have hvsm : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ v y := fun y hy =>
    contMDiffAt_potential (fun i => hψ i y hy) hσ b
  obtain ⟨X, hXsm, hXoff, hXzero, hXneg⟩ := exists_field_integral_neg (y₀ := y₀) (V := V')
    (wt := fun z => u z + v z) (c := c) (C := 2 * C) (s := s) hS.isClosed hS.finite_mass
    (hS.null_sing hn) hV' hregV (fun i y hy => hesm i y (hV'V hy)) (fun y hy => heon y (hV'V hy))
    (fun y hy => (hwt y (hV'V hy)).add (hvsm y (hV'V hy))) hf hf0 hfc hfV hO hO1 hc
    (by positivity) hs2
    (fun y hy hyf hyO => by
      have h1 := hu_ge y (hV'V (hfV hyf))
      have h2 : ε * m ≤ ε * chartSq (n := n) x y :=
        mul_le_mul_of_nonneg_left (hmO y hyf hyO) hε.le
      have h3 := hv0 y
      linarith)
    (fun y hy hyV hlt => by
      have hyV₀ := hV'V hyV
      have h1 := hu0 y hyV₀
      have h2 := hv0 y
      refine ⟨by linarith, fun ν hν => ?_⟩
      have hsmall : 16 * C * b * v y ≤ 1 := by
        have h3 : v y ≤ 1 / (16 * C * b + 1) := by linarith
        have h4 : (0 : ℝ) ≤ 16 * C * b := by positivity
        calc 16 * C * b * v y ≤ (16 * C * b + 1) * (1 / (16 * C * b + 1)) := by
              refine mul_le_mul (by linarith) h3 h2 (by positivity)
          _ = 1 := by field_simp
      have hξ : ∀ k ∈ t, ∀ i, |ψ y i - ξ k i| < ρ := by
        intro k hk i
        obtain ⟨z, hz, hzξ⟩ := (hξr k hk).1
        have h3 := (hV'sub hyV).1.1.2 i
        have h4 := (hV'sub (hKV' hz)).1.1.2 i
        rw [← hzξ]
        calc |ψ y i - ψ z i| = |(ψ y i - ψ x i) - (ψ z i - ψ x i)| := by congr 1; ring
          _ ≤ |ψ y i - ψ x i| + |ψ z i - ψ x i| := abs_sub _ _
          _ < ρ := by linarith
      exact hypTrace_add_potential_le hV hesm hψ hwt hσ hb1 hyV₀ (heon y hyV₀) hν hC
        (fun k hk => ((hV'sub hyV).1.1.1 (ξ k) (hξ k hk)).1 ν hν)
        (fun k hk => ((hV'sub hyV).1.1.1 (ξ k) (hξ k hk)).2) (hb y hyV₀ ν hν) hsmall)
    hy₀O (by change u y₀ + v y₀ < s; linarith) (fun N hN hyN => hS.support y₀ hy₀S N hN hyN)
  refine absurd (integral_eq_zero_of_eventually hS.isClosed hS.stationary hXsm ?_) hXneg.ne
  intro y hyS hyb
  by_cases hyf : y ∈ tsupport f
  · refine hXzero y (hfV hyf) ?_
    have h1 := hvK y ⟨⟨hyS, hyb⟩, hyf⟩
    have h2 := hu0 y (hV'V (hfV hyf))
    change s < u y + v y
    linarith
  · exact hXoff y hyf

end FreeBoundaryYau
