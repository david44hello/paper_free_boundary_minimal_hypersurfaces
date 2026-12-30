-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs

/-!
# The tangent plane of a sheet is the range of the derivative of its parametrization
-/

@[expose] public section

open Set Filter Topology Bundle Manifold
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

private lemma derivative_remainder_bound {k m : ℕ} {f : Euc k → Euc m}
    {D : Euc k →L[ℝ] Euc m} {y : Euc k}
    (hf : HasFDerivAt f D y) (hD : Function.Injective D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, ‖f z - f y - D (z - y)‖ ≤ ε * ‖f z - f y‖ := by
  let e := LinearEquiv.ofInjective D.toLinearMap hD
  let L := e.symm.toLinearMap.toContinuousLinearMap
  let K : ℝ := ‖L‖ + 1
  have hK : 0 < K := by
    unfold K
    positivity
  have hbound (w : Euc k) : ‖w‖ ≤ K * ‖D w‖ := by
    have hL : L (e w) = w := e.symm_apply_apply w
    have h := L.le_opNorm (e w)
    rw [hL] at h
    change ‖w‖ ≤ ‖L‖ * ‖D w‖ at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  let δ : ℝ := ε / ((1 + ε) * K)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  have hsmall :
      ∀ᶠ z in 𝓝 y, ‖f z - f y - D (z - y)‖ ≤ δ * ‖z - y‖ :=
    hf.isLittleO.bound hδ
  filter_upwards [hsmall] with z hz
  have h₁ :
      (1 + ε) * ‖f z - f y - D (z - y)‖ ≤ ε * ‖D (z - y)‖ := by
    calc
      _ ≤ (1 + ε) * (δ * (K * ‖D (z - y)‖)) :=
        mul_le_mul_of_nonneg_left
          (hz.trans (mul_le_mul_of_nonneg_left (hbound _) hδ.le)) (by positivity)
      _ = ε * ‖D (z - y)‖ := by
        unfold δ
        field_simp <;> ring
  have h₂ : ‖D (z - y)‖ ≤ ‖f z - f y‖ + ‖f z - f y - D (z - y)‖ := by
    simpa only [sub_sub_cancel] using
      (norm_sub_le (f z - f y) (f z - f y - D (z - y)))
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hε.le]

private lemma cone_limit_mem_range {k m : ℕ} {f : Euc k → Euc m}
    {D : Euc k →L[ℝ] Euc m} {y : Euc k} {T : Set (Euc m)}
    (hf : HasFDerivAt f D y) (hD : Function.Injective D)
    (hinv : ∀ V ∈ 𝓝 y, ∀ᶠ p in 𝓝[T] (f y), ∃ z ∈ V, f z = p)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (c : ι → ℝ) (d : ι → Euc m) {v : Euc m}
    (hd : Tendsto d l (𝓝 0))
    (ht : ∀ᶠ i in l, f y + d i ∈ T)
    (hv : Tendsto (fun i => c i • d i) l (𝓝 v)) :
    v ∈ LinearMap.range D.toLinearMap := by
  have hp : Tendsto (fun i => f y + d i) l (𝓝[T] (f y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ht⟩
    simpa using (tendsto_const_nhds (x := f y)).add hd
  have hclosed : IsClosed (LinearMap.range D.toLinearMap : Set (Euc m)) :=
    (LinearMap.range D.toLinearMap).closed_of_finiteDimensional
  change v ∈ (LinearMap.range D.toLinearMap : Set (Euc m))
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := (ε / 2) / (‖v‖ + 1)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  let V : Set (Euc k) :=
    {z | ‖f z - f y - D (z - y)‖ ≤ δ * ‖f z - f y‖}
  have hV : V ∈ 𝓝 y := derivative_remainder_bound hf hD hδ
  have hnear : ∀ᶠ i in l, dist (c i • d i) v < min (ε / 2) 1 :=
    Metric.tendsto_nhds.mp hv _ (by positivity)
  obtain ⟨i, hi, z, hz, he⟩ :=
    (hnear.and (hp.eventually (hinv V hV))).exists
  have hi₁ : dist (c i • d i) v < ε / 2 := (lt_min_iff.mp hi).1
  have hi₂ : dist (c i • d i) v < 1 := (lt_min_iff.mp hi).2
  have hb : ‖c i • d i‖ ≤ ‖v‖ + 1 := by
    calc
      _ = ‖c i • d i - v + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖c i • d i - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 1 := by
        rw [← dist_eq_norm]
        linarith
  change ‖f z - f y - D (z - y)‖ ≤ δ * ‖f z - f y‖ at hz
  rw [he, add_sub_cancel_left] at hz
  have herr : dist (c i • d i) (D (c i • (z - y))) ≤ ε / 2 := by
    calc
      _ = ‖c i‖ * ‖d i - D (z - y)‖ := by
        rw [dist_eq_norm, map_smul, ← smul_sub, norm_smul]
      _ ≤ ‖c i‖ * (δ * ‖d i‖) :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = δ * ‖c i • d i‖ := by
        rw [norm_smul]
        ring
      _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hb hδ.le
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨D (c i • (z - y)), ⟨c i • (z - y), rfl⟩, ?_⟩
  apply lt_of_le_of_lt (dist_triangle v (c i • d i) _)
  rw [dist_comm v]
  linarith

private lemma tangentConeAt_le_derivative_range {k m : ℕ} {f : Euc k → Euc m}
    {D : Euc k →L[ℝ] Euc m} {y : Euc k} {T : Set (Euc m)}
    (hf : HasFDerivAt f D y) (hD : Function.Injective D)
    (hinv : ∀ V ∈ 𝓝 y, ∀ᶠ p in 𝓝[T] (f y), ∃ z ∈ V, f z = p) :
    tangentConeAt ℝ T (f y) ⊆ LinearMap.range D.toLinearMap := by
  intro v hv
  first
  | obtain ⟨c, d, hs⟩ := mem_tangentConeAt_iff_exists_seq.mp hv
    have hseq :
        Tendsto d atTop (𝓝 0) ∧
        (∀ᶠ i in atTop, f y + d i ∈ T) ∧
        Tendsto (fun i => c i • d i) atTop (𝓝 v) := by
      first
      | exact hs
      | exact hs.2
      | tauto
    exact cone_limit_mem_range hf hD hinv c d hseq.1 hseq.2.1 hseq.2.2
  | obtain ⟨ι, l, hl, c, d, hs⟩ := exists_fun_of_mem_tangentConeAt hv
    have hseq :
        Tendsto d l (𝓝 0) ∧
        (∀ᶠ i in l, f y + d i ∈ T) ∧
        Tendsto (fun i => c i • d i) l (𝓝 v) := by
      first
      | exact hs
      | exact hs.2
      | tauto
    exact cone_limit_mem_range hf hD hinv c d hseq.1 hseq.2.1 hseq.2.2

/-- The tangent cone of the image of an immersion lies in the range of the derivative. -/
theorem tangentConeAt_subset_range {k m : ℕ} {f : Euc k → Euc m}
    {D : Euc k →L[ℝ] Euc m} {y : Euc k} {T : Set (Euc m)}
    (hf : HasFDerivAt f D y) (hD : Function.Injective D)
    (hinv : ∀ V ∈ 𝓝 y, ∀ᶠ p in 𝓝[T] (f y), ∃ z ∈ V, f z = p) :
    tangentConeAt ℝ T (f y) ⊆ LinearMap.range D.toLinearMap :=
  tangentConeAt_le_derivative_range hf hD hinv

private lemma derivative_mem_tangentConeAt {k m : ℕ} {f : Euc k → Euc m}
    {D : Euc k →L[ℝ] Euc m} {y : Euc k} {T : Set (Euc m)}
    (hf : HasFDerivAt f D y) (hsub : ∀ᶠ z in 𝓝 y, f z ∈ T)
    (w : Euc k) :
    D w ∈ tangentConeAt ℝ T (f y) := by
  have hpre : f ⁻¹' T ∈ 𝓝 y := hsub
  have hw : w ∈ tangentConeAt ℝ (f ⁻¹' T) y := by
    have heq : tangentConeAt ℝ (f ⁻¹' T) y = Set.univ := by
      apply tangentConeAt_of_mem_nhds
      exact hpre
    rw [heq]
    exact Set.mem_univ _
  have hf' : HasFDerivWithinAt f D (f ⁻¹' T) y := hf.hasFDerivWithinAt
  have hmono :
      tangentConeAt ℝ (f '' (f ⁻¹' T)) (f y) ⊆ tangentConeAt ℝ T (f y) := by
    apply tangentConeAt_mono
    exact Set.image_preimage_subset f T
  first
  | exact hmono (hf'.mapsTo_tangent_cone hw)
  | exact hf'.mapsTo_tangent_cone (show MapsTo f (f ⁻¹' T) T from
      fun _ h => h) hw

/-- The tangent cone of an embedded image: if `f` is differentiable at `y` with injective derivative
`D`, and points of `T` near `f y` are images of points near `y`, then the span of the tangent cone of
`T` at `f y` is the range of `D`. -/
theorem span_tangentConeAt_eq_range {k m : ℕ} {f : Euc k → Euc m} {D : Euc k →L[ℝ] Euc m}
    {y : Euc k} {T : Set (Euc m)} (hf : HasFDerivAt f D y) (hD : Function.Injective D)
    (hsub : ∀ᶠ z in 𝓝 y, f z ∈ T)
    (hinv : ∀ V ∈ 𝓝 y, ∀ᶠ p in 𝓝[T] (f y), ∃ z ∈ V, f z = p) :
    Submodule.span ℝ (tangentConeAt ℝ T (f y)) = LinearMap.range D.toLinearMap := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (tangentConeAt_le_derivative_range hf hD hinv)
  · rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span (derivative_mem_tangentConeAt hf hsub w)

/-- For an interior sheet the tangent plane is the range of the derivative of the
parametrization. -/
theorem tangentPlane_eq_range (n : ℕ) {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {S W : Set M} {F : Euc n → M} (hW : IsOpen W)
    (hF : ContMDiffOn (𝓡 n) (𝓡∂ (n + 1)) ∞ F (Metric.ball 0 1))
    (hF' : ∀ y ∈ Metric.ball (0 : Euc n) 1, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y))
    (hFe : IsEmbedding ((Metric.ball (0 : Euc n) 1).domRestrict F))
    (hFS : F '' Metric.ball 0 1 = S ∩ W) {y : Euc n} (hy : y ∈ Metric.ball (0 : Euc n) 1) :
    tangentPlane n S (F y) =
      LinearMap.range (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y).toLinearMap := by
  let B : Set (Euc n) := Metric.ball 0 1
  let φ := extChartAt (𝓡∂ (n + 1)) (F y)
  let f : Euc n → Euc (n + 1) := fun z => φ (F z)
  let D : Euc n →L[ℝ] Euc (n + 1) := mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y
  let T : Set (Euc (n + 1)) := φ '' (S ∩ φ.source)
  have hB : B ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
  have hFy : ContMDiffAt (𝓡 n) (𝓡∂ (n + 1)) ∞ F y :=
    hF.contMDiffAt hB
  have hdiff : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) F y :=
    hFy.mdifferentiableAt (by simp)
  have hf : HasFDerivAt f D y := by
    have hd : HasFDerivWithinAt f D (Set.range (𝓡 n)) y :=
      hdiff.hasMFDerivAt.2
    have hr : Set.range (𝓡 n) = Set.univ := by
      ext z
      exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨z, rfl⟩⟩
    rw [hr] at hd
    exact hasFDerivWithinAt_univ.mp hd
  have hD : Function.Injective D := hF' y hy
  have hsrc : φ.source ∈ 𝓝 (F y) := by
    first
    | apply extChartAt_source_mem_nhds
    | unfold φ
      rw [extChartAt_source]
      exact (chartAt _ _).open_source.mem_nhds (mem_chart_source _ _)
  have hsub : ∀ᶠ z in 𝓝 y, f z ∈ T := by
    have hφ : F ⁻¹' φ.source ∈ 𝓝 y :=
      hFy.continuousAt.preimage_mem_nhds hsrc
    filter_upwards [hB, hφ] with z hz hzφ
    have hzSW : F z ∈ S ∩ W := by
      rw [← hFS]
      exact ⟨z, hz, rfl⟩
    exact ⟨F z, ⟨hzSW.1, hzφ⟩, rfl⟩
  have hySW : F y ∈ S ∩ W := by
    rw [← hFS]
    exact ⟨y, hy, rfl⟩
  have hT : T ⊆ φ.target := by
    rintro _ ⟨s, hs, rfl⟩
    exact φ.map_source hs.2
  have hsym : Tendsto φ.symm (𝓝[T] (φ (F y))) (𝓝 (F y)) := by
    have hc : ContinuousWithinAt φ.symm φ.target (φ (F y)) := by
      first
      | apply ContinuousAt.continuousWithinAt
        apply continuousAt_extChartAt_symm
      | have hon : ContinuousOn φ.symm φ.target := by
          apply continuousOn_extChartAt_symm
        exact hon _ (φ.map_source (mem_of_mem_nhds hsrc))
    have hc' := hc.mono hT
    change Tendsto φ.symm (𝓝[T] (φ (F y))) (𝓝 (φ.symm (φ (F y)))) at hc'
    rw [φ.left_inv (mem_of_mem_nhds hsrc)] at hc'
    exact hc'
  have hinv : ∀ V ∈ 𝓝 y, ∀ᶠ p in 𝓝[T] (f y), ∃ z ∈ V, f z = p := by
    intro V hV
    let b : B := ⟨y, hy⟩
    have hVB : (Subtype.val : B → Euc n) ⁻¹' V ∈ 𝓝 b :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hV
    rw [hFe.isInducing.nhds_eq_comap] at hVB
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hVB
    change U ∈ 𝓝 (F y) at hU
    have hWU : W ∩ U ∈ 𝓝 (F y) :=
      inter_mem (hW.mem_nhds hySW.2) hU
    have hnear : ∀ᶠ p in 𝓝[T] (φ (F y)), φ.symm p ∈ W ∩ U :=
      hsym.eventually (show ∀ᶠ s in 𝓝 (F y), s ∈ W ∩ U from hWU)
    change ∀ᶠ p in 𝓝[T] (φ (F y)), ∃ z ∈ V, f z = p
    filter_upwards [self_mem_nhdsWithin, hnear] with p hp hp'
    obtain ⟨s, hs, rfl⟩ := hp
    change φ.symm (φ s) ∈ W ∩ U at hp'
    rw [φ.left_inv hs.2] at hp'
    have hsF : s ∈ F '' Metric.ball 0 1 := by
      rw [hFS]
      exact ⟨hs.1, hp'.1⟩
    obtain ⟨q, hq, rfl⟩ := hsF
    exact ⟨q, @hUV ⟨q, hq⟩ hp'.2, rfl⟩
  exact span_tangentConeAt_eq_range (f := f) (D := D) (y := y) (T := T)
    hf hD hsub hinv

end FreeBoundaryYau
