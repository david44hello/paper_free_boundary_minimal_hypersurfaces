-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.OrientedInterior
public import FreeBoundaryYau.GraphSign
public import FreeBoundaryYau.ChartLipschitz

/-!
# Two hypersurfaces that meet in a small set, at a point of both regular interiors

Proof of Lemma 2.3: one of them lies locally on one side of the other.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff NNReal

noncomputable section

namespace FreeBoundaryYau

private lemma injective_linear_norm_bound {n : ℕ}
    (L : Euc n →L[ℝ] Euc (n + 1)) (hinj : Function.Injective L) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ≤ K * ‖L v‖ := by
  let e := LinearEquiv.ofInjective L.toLinearMap hinj
  let R := e.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖R‖ + 1, by positivity, ?_⟩
  intro v
  have hb := R.le_opNorm (e v)
  change ‖e.symm (e v)‖ ≤ ‖R‖ * ‖L v‖ at hb
  rw [e.symm_apply_apply] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

private lemma dist_bound_arithmetic {a b K c : ℝ}
    (hKc : K * c = 1 / 2) (h : a ≤ K * (b + c * a)) :
    a ≤ (2 * K) * b := by
  rw [mul_add, ← mul_assoc K c, hKc] at h
  linarith only [h]

set_option maxHeartbeats 2000000 in
private lemma exists_local_dist_bound_of_strict
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {L : E →L[ℝ] F}
    (hstrict : HasStrictFDerivAt G L 0)
    {K : ℝ} (hK : 0 < K) (hL : ∀ v, ‖v‖ ≤ K * ‖L v‖) :
    ∃ K' : ℝ≥0, ∃ V ∈ 𝓝 (0 : E),
      ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ (K' : ℝ) * dist (G y) (G z) := by
  let c : ℝ := (2 * K)⁻¹
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hKc : K * c = 1 / 2 := by
    dsimp [c]
    field_simp
  have herr : ∀ᶠ p : E × E in 𝓝 ((0 : E), (0 : E)),
      ‖G p.1 - G p.2 - L (p.1 - p.2)‖ ≤ c * ‖p.1 - p.2‖ :=
    hstrict.isLittleO.def hc
  rw [nhds_prod_eq] at herr
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp herr
  refine ⟨⟨2 * K, by positivity⟩, s ∩ t, inter_mem hs ht, ?_⟩
  intro y hy z hz
  have hrem : ‖G y - G z - L (y - z)‖ ≤ c * ‖y - z‖ :=
    hst (show (y, z) ∈ s ×ˢ t from ⟨hy.1, hz.2⟩)
  have hsum : ‖L (y - z)‖ ≤ ‖G y - G z‖ + c * ‖y - z‖ := by
    have h := norm_sub_le (G y - G z) (G y - G z - L (y - z))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl hrem)
  have hb := (hL (y - z)).trans (mul_le_mul_of_nonneg_left hsum hK.le)
  change dist y z ≤ (2 * K) * dist (G y) (G z)
  rw [dist_eq_norm, dist_eq_norm]
  exact dist_bound_arithmetic hKc hb

set_option maxHeartbeats 2000000 in
private lemma exists_local_dist_bound {n : ℕ} {G : Euc n → Euc (n + 1)}
    (hG : ContDiffAt ℝ 1 G 0) (hinj : Function.Injective (fderiv ℝ G 0)) :
    ∃ K : ℝ≥0, ∃ V ∈ 𝓝 (0 : Euc n),
      ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ (K : ℝ) * dist (G y) (G z) := by
  let L := fderiv ℝ G 0
  obtain ⟨K, hK, hL⟩ := injective_linear_norm_bound L hinj
  have hdG : HasFDerivAt G L 0 :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  have hstrict : HasStrictFDerivAt G L 0 := by
    apply hG.hasStrictFDerivAt
    all_goals
      first
      | exact hdG
      | simp
  exact exists_local_dist_bound_of_strict hstrict hK hL

/-- An immersion of class `C¹` does not decrease small distances by more than a factor. -/
theorem exists_dist_bound {n : ℕ} {G : Euc n → Euc (n + 1)}
    (hG : ContDiffAt ℝ 1 G 0) (hinj : Function.Injective (fderiv ℝ G 0)) :
    ∃ K : ℝ≥0, ∃ V ∈ 𝓝 (0 : Euc n), ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ (K : ℝ) * dist (G y) (G z) :=
  exists_local_dist_bound hG hinj

private lemma lipschitz_image_hausdorff_null
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {d : ℝ} (hd : 0 ≤ d) {s : Set X} {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : μH[d] s = 0) :
    μH[d] (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le hd
  exact le_antisymm (h.trans (by simp [hs])) bot_le

private lemma hausdorff_null_of_dist_bound {n : ℕ}
    {G : Euc n → Euc (n + 1)} {B : Set (Euc n)} {K : ℝ≥0}
    {d : ℝ} (hd : 0 ≤ d)
    (hK : ∀ y ∈ B, ∀ z ∈ B, dist y z ≤ (K : ℝ) * dist (G y) (G z))
    (hnull : μH[d] (G '' B) = 0) :
    μH[d] B = 0 := by
  classical
  have hchoice : ∀ z : Euc (n + 1), ∃ y : Euc n,
      z ∈ G '' B → y ∈ B ∧ G y = z := by
    intro z
    by_cases hz : z ∈ G '' B
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨y, fun _ => ⟨hy, rfl⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose F hF using hchoice
  have hLip : LipschitzOnWith K F (G '' B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have h := hK (F z) (hF z hz).1 (F w) (hF w hw).1
    rwa [(hF z hz).2, (hF w hw).2] at h
  have hsub : B ⊆ F '' (G '' B) := by
    intro y hy
    have hm : G y ∈ G '' B := ⟨y, hy, rfl⟩
    refine ⟨G y, hm, ?_⟩
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have h := hK (F (G y)) (hF (G y) hm).1 y hy
    simpa only [(hF (G y) hm).2, dist_self, mul_zero] using h
  exact measure_mono_null hsub (lipschitz_image_hausdorff_null hd hLip hnull)

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- The points of an immersed disk that lie in a set of `(n - 1)`-dimensional measure zero correspond to a set of parameters of
measure zero. -/
theorem exists_null_preimage (hn : 1 ≤ n) {A U : Set M} {x : M} (hU : U ∈ 𝓝 x) (hA : μH[(n : ℝ) - 1] (A ∩ U) = 0)
    {G : Euc n → Euc (n + 1)} (h0 : G 0 = extChartAt (𝓡∂ (n + 1)) x x) (hG : ContDiffAt ℝ 1 G 0)
    (hinj : Function.Injective (fderiv ℝ G 0)) :
    ∃ ρ > 0, μH[(n : ℝ) - 1] {y | y ∈ ball (0 : Euc n) ρ ∧ G y ∈ chartSet x A} = 0 := by
  let φ := extChartAt (𝓡∂ (n + 1)) x
  have hd : 0 ≤ (n : ℝ) - 1 := by
    apply sub_nonneg.mpr
    exact_mod_cast hn
  obtain ⟨K, V, hV, hK⟩ := exists_local_dist_bound hG hinj
  obtain ⟨C, t, ht, hLip⟩ := exists_lipschitzOnWith_extChartAt (n := n) x
  have hAt : μH[(n : ℝ) - 1] (A ∩ U ∩ t) = 0 :=
    measure_mono_null inter_subset_left hA
  have hφnull : μH[(n : ℝ) - 1] (φ '' (A ∩ U ∩ t)) = 0 :=
    lipschitz_image_hausdorff_null hd (hLip.mono inter_subset_right) hAt
  have hsrc : x ∈ φ.source := by
    apply mem_extChartAt_source
  have hc : ContinuousOn φ.symm φ.target := by
    apply continuousOn_extChartAt_symm
  have hinv : Tendsto φ.symm (𝓝[φ.target] (φ x)) (𝓝 x) := by
    have h := (hc (φ x) (φ.map_source hsrc)).tendsto
    rwa [φ.left_inv hsrc] at h
  have hpre : φ.symm ⁻¹' (U ∩ t) ∈ 𝓝[φ.target] (φ x) :=
    hinv (inter_mem hU ht)
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  have hGx : Tendsto G (𝓝 0) (𝓝 (φ x)) := by
    have h := hG.continuousAt.tendsto
    rw [h0] at h
    exact h
  have hGW : G ⁻¹' W ∈ 𝓝 (0 : Euc n) := hGx hW
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hGW)
  refine ⟨ρ, hρ, ?_⟩
  apply hausdorff_null_of_dist_bound (G := G) (K := K) hd
  · intro y hy z hz
    exact hK y (hρsub hy.1).1 z (hρsub hz.1).1
  · refine measure_mono_null ?_ hφnull
    rintro _ ⟨y, ⟨hy, hyA⟩, rfl⟩
    have hq : φ.symm (G y) ∈ U ∩ t :=
      hsub ⟨(hρsub hy).2, hyA.1⟩
    exact ⟨φ.symm (G y), ⟨⟨hyA.2, hq.1⟩, hq.2⟩, φ.right_inv hyA.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two hypersurfaces that meet near a point of both regular interiors only in a set of `(n - 1)`-dimensional measure zero: the second lies on
one side of the first. -/
theorem liesOnOneSide_of_regInterior (hn : 2 ≤ n) {S S' U : Set M} {x : M} (hx : x ∈ regInterior n S)
    (hx' : x ∈ regInterior n S') (hU : U ∈ 𝓝 x) (hnull : μH[(n : ℝ) - 1] (S ∩ S' ∩ U) = 0) :
    LiesOnOneSide (n := n) S S' x := by
  have hsrc : x ∈ (extChartAt (𝓡∂ (n + 1)) x).source := by
    apply mem_extChartAt_source
  have hS : IsInteriorSheet n S x := hx.2.1
  have hS' : IsInteriorSheet n S' x := hx'.2.1
  obtain ⟨G, hG⟩ := hS.exists_param hsrc
  obtain ⟨G', hG'⟩ := hS'.exists_param hsrc
  obtain ⟨e, he⟩ := exists_not_mem_range (fderiv ℝ G 0)
  obtain ⟨f, Q, hQ, hxQ, _, hf, hzero, hpos, _⟩ :=
    hG.exists_side he (V₀ := univ) (N₀ := univ) univ_mem univ_mem
  obtain ⟨ρ, hρ, hpre⟩ :=
    exists_null_preimage (n := n) (A := S ∩ S') (by omega) hU hnull
      hG'.zero hG'.contDiff hG'.injective
  have hQ0 : Q ∈ 𝓝 (G' 0) := by
    rw [hG'.zero]
    exact hQ.mem_nhds hxQ
  have hnearQ : ∀ᶠ y in 𝓝 (0 : Euc n), G' y ∈ Q :=
    hG'.contDiff.continuousAt.tendsto hQ0
  have hnearρ : ∀ᶠ y in 𝓝 (0 : Euc n), y ∈ ball (0 : Euc n) ρ :=
    ball_mem_nhds _ hρ
  have hnearDiff : ∀ᶠ y in 𝓝 (0 : Euc n), ContDiffAt ℝ 1 G' y :=
    hG'.contDiff.eventually (by simp)
  have hnear := hnearρ.and (hnearQ.and (hG'.mem.and hnearDiff))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hc : ContinuousOn (f ∘ G') (ball (0 : Euc n) r) := by
    intro y hy
    obtain ⟨_, hyQ, _, hyd⟩ := hsub hy
    exact ((hf (G' y) hyQ).continuousAt.comp hyd.continuousAt).continuousWithinAt
  have hint : (interior (ball (0 : Euc n) r)).Nonempty := by
    rw [isOpen_ball.interior_eq]
    exact ⟨0, mem_ball_self hr⟩
  have hz : ∀ y ∈ ball (0 : Euc n) r, (f ∘ G') y = 0 →
      y ∈ {y | y ∈ ball (0 : Euc n) ρ ∧ G' y ∈ chartSet x (S ∩ S')} := by
    intro y hy hfy
    obtain ⟨hyρ, hyQ, hyS', _⟩ := hsub hy
    have hyS : G' y ∈ chartSet x S := (hzero (G' y) hyQ).mpr hfy
    exact ⟨hyρ, hyS.1, hyS.2, hyS'.2⟩
  have hsign := sign_of_zeros_subset_null hn (convex_ball (0 : Euc n) r)
    hint hpre hc hz
  have hsurj := hG'.surj (ball (0 : Euc n) r) (ball_mem_nhds _ hr)
  rw [hG'.zero] at hsurj
  let N : Set (Euc (n + 1)) :=
    Q ∩ {z | z ∈ chartSet x S' → ∃ y ∈ ball (0 : Euc n) r, G' y = z}
  have hN : N ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x) :=
    inter_mem (hQ.mem_nhds hxQ) hsurj
  have hne : fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x) ≠ 0 := by
    intro h
    have hp := hpos _ hxQ
    rw [h] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  refine ⟨N, hN, ?_⟩
  rcases hsign with hp | hm
  · refine ⟨f, fun z hz => hf z hz.1, hne, fun z hz _ => hzero z hz.1, ?_⟩
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := hz.2 hz'
    exact hp y hy
  · refine ⟨fun z => -f z, fun z hz => (hf z hz.1).neg, ?_, ?_, ?_⟩
    · have hdf := (hf _ hxQ).differentiableAt (by simp)
      have hdneg := hdf.hasFDerivAt.neg.fderiv
      intro h
      exact (neg_ne_zero.mpr hne) (hdneg.symm.trans h)
    · intro z hz _
      simpa only [neg_eq_zero] using hzero z hz.1
    · intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := hz.2 hz'
      exact neg_nonneg.mpr (hm y hy)

end FreeBoundaryYau
