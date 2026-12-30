-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Geometry.Manifold.Immersion

/-!
# The regular part is relatively open and the singular set is closed
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

/-- Reparametrization of a sheet by a smooth open embedding `φ` with injective derivative. -/
theorem sheet_comp {EP EQ EM HP HQ HM P Q M : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace P] [ChartedSpace HP P] [TopologicalSpace Q] [ChartedSpace HQ Q]
    [TopologicalSpace M] [ChartedSpace HM M]
    {S W : Set M} {F : Q → M} {B : Set Q} {φ : P → Q} {A : Set P}
    (hB : IsOpen B) (hW : IsOpen W) (hF : ContMDiffOn IQ IM ∞ F B)
    (hF' : ∀ y ∈ B, Function.Injective (mfderiv IQ IM F y)) (hFe : IsEmbedding (B.domRestrict F))
    (hFS : F '' B = S ∩ W) (hA : IsOpen A) (hφ : ContMDiffOn IP IQ ∞ φ A)
    (hφ' : ∀ y ∈ A, Function.Injective (mfderiv IP IQ φ y)) (hφe : IsEmbedding (A.domRestrict φ))
    (hmaps : MapsTo φ A B) (himage : IsOpen (φ '' A)) :
    ContMDiffOn IP IM ∞ (F ∘ φ) A ∧
      (∀ y ∈ A, Function.Injective (mfderiv IP IM (F ∘ φ) y)) ∧
      IsEmbedding (A.domRestrict (F ∘ φ)) ∧ ∃ W', IsOpen W' ∧ (F ∘ φ) '' A = S ∩ W' := by
  refine ⟨hF.comp hφ hmaps, fun y hy => ?_, ?_, ?_⟩
  · have h1 : MDifferentiableAt IQ IM F (φ y) :=
      (hF.contMDiffAt (hB.mem_nhds (hmaps hy))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt IP IQ φ y :=
      (hφ.contMDiffAt (hA.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [mfderiv_comp y h1 h2]
    exact (hF' _ (hmaps hy)).comp (hφ' y hy)
  · have hcod : IsEmbedding (hmaps.restrict φ A B) := by
      refine IsEmbedding.of_comp ?_ continuous_subtypeVal hφe
      exact hφe.continuous.subtype_mk _
    exact hFe.comp hcod
  · obtain ⟨W₀, hW₀, hpre⟩ := hFe.isInducing.isOpen_iff.1 (himage.preimage continuous_subtypeVal)
    refine ⟨W ∩ W₀, hW.inter hW₀, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : F (φ y) ∈ S ∩ W := hFS ▸ mem_image_of_mem F (hmaps hy)
      have h2 : (⟨φ y, hmaps hy⟩ : B) ∈ B.domRestrict F ⁻¹' W₀ := by
        rw [hpre]; exact mem_image_of_mem φ hy
      exact ⟨h1.1, h1.2, h2⟩
    · rintro ⟨hxS, hxW, hxW₀⟩
      obtain ⟨q, hq, rfl⟩ : x ∈ F '' B := hFS ▸ ⟨hxS, hxW⟩
      have h2 : (⟨q, hq⟩ : B) ∈ B.domRestrict F ⁻¹' W₀ := hxW₀
      rw [hpre] at h2
      obtain ⟨y, hy, hyq⟩ := h2
      exact ⟨y, hy, by simp only [Function.comp_apply, hyq]⟩

section Param

variable {n : ℕ}

/-- The affine parametrization `w ↦ z + ρ w` of a ball. -/
def ballParam (z : Euc n) (ρ : ℝ) (w : Euc n) : Euc n := z + ρ • w

theorem hasFDerivAt_ballParam (z : Euc n) (ρ : ℝ) (w : Euc n) :
    HasFDerivAt (ballParam z ρ) (ρ • ContinuousLinearMap.id ℝ (Euc n)) w :=
  ((ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt.const_smul ρ).const_add z

theorem contDiff_ballParam (z : Euc n) (ρ : ℝ) : ContDiff ℝ ∞ (ballParam z ρ) := by
  unfold ballParam
  fun_prop

theorem isOpenEmbedding_ballParam (z : Euc n) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsOpenEmbedding (ballParam z ρ) :=
  ((Homeomorph.smulOfNeZero (α := Euc n) ρ hρ).trans (Homeomorph.addLeft z)).isOpenEmbedding

theorem injective_smul_id {ρ : ℝ} (hρ : ρ ≠ 0) :
    Function.Injective (ρ • ContinuousLinearMap.id ℝ (Euc n)) := fun v w h => by
  simpa [hρ] using h

theorem injective_mfderiv_of_hasFDerivAt {f : Euc n → Euc n} {f' : Euc n →L[ℝ] Euc n} {x : Euc n}
    (h : HasFDerivAt f f' x) (hi : Function.Injective f') :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact (NormedSpace.fromTangentSpace (f x)).symm.injective.comp
    (hi.comp (NormedSpace.fromTangentSpace x).injective)

/-- Around every point of an open subset of the half space off the boundary there is a smooth ball
parametrization into the half space. -/
theorem exists_halfSpace_param [NeZero n] {B : Set (EuclideanHalfSpace n)} (hB : IsOpen B)
    {z : EuclideanHalfSpace n} (hz : z ∈ B) (hz0 : 0 < z.1 0) :
    ∃ φ : Euc n → EuclideanHalfSpace n, φ 0 = z ∧
      ContMDiffOn (𝓡 n) (𝓡∂ n) ∞ φ (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : Euc n) 1, Function.Injective (mfderiv (𝓡 n) (𝓡∂ n) φ w)) ∧
      IsEmbedding ((Metric.ball (0 : Euc n) 1).domRestrict φ) ∧
      MapsTo φ (Metric.ball 0 1) B ∧ IsOpen (φ '' Metric.ball 0 1) := by
  have hU : IsOpen ({y : Euc n | 0 < y 0} ∩ (𝓡∂ n).symm ⁻¹' B) :=
    (isOpen_lt continuous_const (by fun_prop)).inter (hB.preimage (𝓡∂ n).continuous_symm)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU ((𝓡∂ n) z)
    ⟨hz0, by rw [mem_preimage, (𝓡∂ n).left_inv]; exact hz⟩
  have hmem : ∀ w ∈ Metric.ball (0 : Euc n) 1, ballParam ((𝓡∂ n) z) ρ w ∈
      {y : Euc n | 0 < y 0} ∩ (𝓡∂ n).symm ⁻¹' B := by
    intro w hw
    refine hball ?_
    simp only [ballParam, Metric.mem_ball, dist_zero_right, dist_self_add_left] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith
  have hrange : ∀ w ∈ Metric.ball (0 : Euc n) 1,
      ballParam ((𝓡∂ n) z) ρ w ∈ range (𝓡∂ n) := by
    intro w hw
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h : 0 < (ballParam ((𝓡∂ n) z) ρ w) 0 := (hmem w hw).1
    exact h.le
  have hIφ : ∀ w ∈ Metric.ball (0 : Euc n) 1,
      (𝓡∂ n) ((𝓡∂ n).symm (ballParam ((𝓡∂ n) z) ρ w)) = ballParam ((𝓡∂ n) z) ρ w :=
    fun w hw => (𝓡∂ n).right_inv (hrange w hw)
  have hsm : ContMDiffOn (𝓡 n) (𝓡∂ n) ∞
      ((𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ) (Metric.ball 0 1) :=
    (𝓡∂ n).contMDiffOn_symm.comp (contDiff_ballParam _ ρ).contMDiff.contMDiffOn hrange
  refine ⟨(𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ, ?_, hsm, ?_, ?_, fun w hw => (hmem w hw).2, ?_⟩
  · change (𝓡∂ n).symm ((𝓡∂ n) z + ρ • (0 : Euc n)) = z
    rw [smul_zero, add_zero, (𝓡∂ n).left_inv]
  · intro w hw
    have h1 : MDifferentiableAt (𝓡 n) (𝓡∂ n) ((𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ) w :=
      (hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ n) (𝓡 n) (𝓡∂ n)
        (((𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ) w) :=
      ((𝓡∂ n).contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have h3 : (𝓡∂ n) ∘ ((𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ) =ᶠ[𝓝 w]
        ballParam ((𝓡∂ n) z) ρ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv using hIφ v hv
    have h4 := mfderiv_comp w h2 h1
    have h5 := injective_mfderiv_of_hasFDerivAt
      ((hasFDerivAt_ballParam ((𝓡∂ n) z) ρ w).congr_of_eventuallyEq h3) (injective_smul_id hρ.ne')
    rw [h4] at h5
    exact Function.Injective.of_comp h5
  · refine IsEmbedding.of_comp (hsm.continuousOn.domRestrict) (𝓡∂ n).continuous ?_
    have h : (𝓡∂ n) ∘ (Metric.ball (0 : Euc n) 1).domRestrict
        ((𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ) =
        ballParam ((𝓡∂ n) z) ρ ∘ Subtype.val := by
      ext1 w
      exact hIφ w w.2
    rw [h]
    exact (isOpenEmbedding_ballParam _ hρ.ne').isEmbedding.comp IsEmbedding.subtypeVal
  · have h : ((𝓡∂ n).symm ∘ ballParam ((𝓡∂ n) z) ρ) '' Metric.ball 0 1 =
        (𝓡∂ n) ⁻¹' (ballParam ((𝓡∂ n) z) ρ '' Metric.ball 0 1) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, (hIφ w hw).symm⟩
      · rintro ⟨w, hw, hx⟩
        exact ⟨w, hw, by rw [Function.comp_apply, hx, (𝓡∂ n).left_inv]⟩
    rw [h]
    exact ((isOpenEmbedding_ballParam _ hρ.ne').isOpenMap _ Metric.isOpen_ball).preimage
      (𝓡∂ n).continuous

/-- Translation of the half space along its boundary. -/
theorem exists_halfSpace_translation [NeZero n] {B : Set (EuclideanHalfSpace n)} (hB : IsOpen B)
    {z : EuclideanHalfSpace n} (hz : z ∈ B) (hz0 : z.1 0 = 0) :
    ∃ (φ : EuclideanHalfSpace n → EuclideanHalfSpace n) (A : Set (EuclideanHalfSpace n)),
      IsOpen A ∧ 0 ∈ A ∧ φ 0 = z ∧ ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ φ A ∧
      (∀ w ∈ A, Function.Injective (mfderiv (𝓡∂ n) (𝓡∂ n) φ w)) ∧
      IsEmbedding (A.domRestrict φ) ∧ MapsTo φ A B ∧ IsOpen (φ '' A) ∧
      ∀ w ∈ A, w.1 0 = 0 → (φ w).1 0 = 0 := by
  have hz1 : ((𝓡∂ n) z) 0 = 0 := hz0
  have hrange : ∀ w : EuclideanHalfSpace n, (𝓡∂ n) w + (𝓡∂ n) z ∈ range (𝓡∂ n) := by
    intro w
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h : 0 ≤ ((𝓡∂ n) w) 0 := w.2
    change 0 ≤ ((𝓡∂ n) w) 0 + ((𝓡∂ n) z) 0
    rwa [hz1, add_zero]
  have hrange' : ∀ w : EuclideanHalfSpace n, (𝓡∂ n) w - (𝓡∂ n) z ∈ range (𝓡∂ n) := by
    intro w
    rw [range_modelWithCornersEuclideanHalfSpace]
    have h : 0 ≤ ((𝓡∂ n) w) 0 := w.2
    change 0 ≤ ((𝓡∂ n) w) 0 - ((𝓡∂ n) z) 0
    rwa [hz1, sub_zero]
  set φ : EuclideanHalfSpace n → EuclideanHalfSpace n :=
    fun w => (𝓡∂ n).symm ((𝓡∂ n) w + (𝓡∂ n) z) with hφdef
  set ψ : EuclideanHalfSpace n → EuclideanHalfSpace n :=
    fun w => (𝓡∂ n).symm ((𝓡∂ n) w - (𝓡∂ n) z) with hψdef
  have hIφ : ∀ w, (𝓡∂ n) (φ w) = (𝓡∂ n) w + (𝓡∂ n) z := fun w => (𝓡∂ n).right_inv (hrange w)
  have hIψ : ∀ w, (𝓡∂ n) (ψ w) = (𝓡∂ n) w - (𝓡∂ n) z := fun w => (𝓡∂ n).right_inv (hrange' w)
  have hφψ : ∀ w, φ (ψ w) = w := fun w => by
    rw [hφdef]; simp only [hIψ, sub_add_cancel, (𝓡∂ n).left_inv]
  have hψφ : ∀ w, ψ (φ w) = w := fun w => by
    rw [hψdef]; simp only [hIφ, add_sub_cancel_right, (𝓡∂ n).left_inv]
  have hφc : Continuous φ :=
    (𝓡∂ n).continuous_symm.comp ((𝓡∂ n).continuous.add continuous_const)
  have hψc : Continuous ψ :=
    (𝓡∂ n).continuous_symm.comp ((𝓡∂ n).continuous.sub continuous_const)
  let e : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n :=
    { toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ,
      continuous_toFun := hφc, continuous_invFun := hψc }
  have hsm : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ φ := by
    rw [← contMDiffOn_univ]
    refine (𝓡∂ n).contMDiffOn_symm.comp (t := range (𝓡∂ n)) ?_ fun w _ => hrange w
    exact ((𝓡∂ n).contMDiff.add contMDiff_const).contMDiffOn
  have hφ0 : φ 0 = z := by
    simp only [hφdef, modelWithCornersEuclideanHalfSpace_zero, zero_add, (𝓡∂ n).left_inv]
  refine ⟨φ, φ ⁻¹' B, hB.preimage hφc, by rw [mem_preimage, hφ0]; exact hz, hφ0,
    hsm.contMDiffOn, ?_, e.isEmbedding.comp IsEmbedding.subtypeVal, fun w hw => hw,
    e.isOpenMap _ (hB.preimage hφc), ?_⟩
  · intro w _
    have h1 : MDifferentiableAt (𝓡∂ n) (𝓡∂ n) φ w := hsm.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ n) (𝓡 n) (𝓡∂ n) (φ w) :=
      ((𝓡∂ n).contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have h2' : MDifferentiableAt (𝓡∂ n) (𝓡 n) (𝓡∂ n) w :=
      ((𝓡∂ n).contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have h3 : (𝓡∂ n) ∘ φ = (fun v : Euc n => v + (𝓡∂ n) z) ∘ (𝓡∂ n) := funext hIφ
    have h4 := mfderiv_comp w h2 h1
    have hadd : HasFDerivAt (fun v : Euc n => v + (𝓡∂ n) z)
        (ContinuousLinearMap.id ℝ (Euc n)) ((𝓡∂ n) w) := (hasFDerivAt_id _).add_const _
    have h5 : Function.Injective (mfderiv (𝓡∂ n) (𝓡 n) (𝓡∂ n) w) :=
      (ModelWithCorners.isImmersionAt (n := 1) (x := w)).mfderiv_injective (by simp)
    have h6 := (injective_mfderiv_of_hasFDerivAt hadd Function.injective_id).comp h5
    rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp w
      hadd.differentiableAt.mdifferentiableAt h2', ← h3, h4] at h6
    exact Function.Injective.of_comp h6
  · intro w _ hw0
    have h1 : ((𝓡∂ n) (φ w)) 0 = ((𝓡∂ n) w) 0 + ((𝓡∂ n) z) 0 := by rw [hIφ]; rfl
    have h2 : ((𝓡∂ n) w) 0 = 0 := hw0
    rw [h2, hz1, add_zero] at h1
    exact h1

end Param

section Open

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- A set that is an interior sheet at `x` is an interior sheet at all nearby points. -/
theorem IsInteriorSheet.eventually {S : Set M} {x : M} (h : IsInteriorSheet n S x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ S ∩ W, IsInteriorSheet n S y := by
  obtain ⟨F, W, hW, hx, hF, hF', hFe, hFS⟩ := h
  refine ⟨W, hW, ?_, ?_⟩
  · have : F 0 ∈ S ∩ W := hFS ▸ mem_image_of_mem F (by simp)
    exact hx ▸ this.2
  · intro y hy
    rw [← hFS] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z hz
    have himg : ballParam z ρ '' Metric.ball 0 1 ⊆ Metric.ball z ρ := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [ballParam, Metric.mem_ball, dist_zero_right, dist_self_add_left] at hw ⊢
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith
    obtain ⟨h1, h2, h3, W', hW', h4⟩ := sheet_comp Metric.isOpen_ball hW hF hF' hFe hFS
      (φ := ballParam z ρ) (IP := 𝓡 n) (A := Metric.ball 0 1) Metric.isOpen_ball
      (contDiff_ballParam z ρ).contMDiff.contMDiffOn
      (fun w _ =>
        injective_mfderiv_of_hasFDerivAt (hasFDerivAt_ballParam z ρ w)
          (injective_smul_id hρ.ne'))
      ((isOpenEmbedding_ballParam z hρ.ne').isEmbedding.comp IsEmbedding.subtypeVal)
      (fun w hw => hball (himg (mem_image_of_mem _ hw)))
      ((isOpenEmbedding_ballParam z hρ.ne').isOpenMap _ Metric.isOpen_ball)
    exact ⟨_, W', hW', by simp [ballParam], h1, h2, h3, h4⟩

/-- A set that is a boundary sheet at `x` is an interior or a boundary sheet at all nearby
points. -/
theorem IsBoundarySheet.eventually [NeZero n] {S : Set M} {x : M} (h : IsBoundarySheet n S x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ S ∩ W, IsInteriorSheet n S y ∨ IsBoundarySheet n S y := by
  obtain ⟨F, B, W, hB, h0B, hW, hx, hF, hF', hFe, hFS, hbd⟩ := h
  refine ⟨W, hW, ?_, ?_⟩
  · have : F 0 ∈ S ∩ W := hFS ▸ mem_image_of_mem F h0B
    exact hx ▸ this.2
  · intro y hy
    rw [← hFS] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rcases z.2.eq_or_lt with hz0 | hz0
    · obtain ⟨φ, A, hA, h0A, hφ0, hφ, hφ', hφe, hmaps, himg, hφbd⟩ :=
        exists_halfSpace_translation hB hz hz0.symm
      obtain ⟨h1, h2, h3, W', hW', h4⟩ := sheet_comp hB hW hF hF' hFe hFS hA hφ hφ' hφe hmaps himg
      exact Or.inr ⟨F ∘ φ, A, W', hA, h0A, hW', by simp [hφ0], h1, h2, h3, h4,
        fun w hw hw0 => hbd _ (hmaps hw) (hφbd w hw hw0)⟩
    · obtain ⟨φ, hφ0, hφ, hφ', hφe, hmaps, himg⟩ := exists_halfSpace_param hB hz hz0
      obtain ⟨h1, h2, h3, W', hW', h4⟩ :=
        sheet_comp hB hW hF hF' hFe hFS Metric.isOpen_ball hφ hφ' hφe hmaps himg
      exact Or.inl ⟨F ∘ φ, W', hW', by simp [hφ0], h1, h2, h3, h4⟩

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [NeZero n]

/-- The regular part of `S` is relatively open in `S`. -/
theorem exists_isOpen_inter_subset_reg {S : Set M} {x : M} (hx : x ∈ reg n S) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ S ∩ W ⊆ reg n S := by
  rcases hx with ⟨hxS, hsheet, W, ν, hW, hxW, hν, hH⟩ | ⟨hxS, hsheet, W, ν, hW, hxW, hν, hH, hort⟩
  · obtain ⟨V, hV, hxV, hVS⟩ := hsheet.eventually
    exact ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, fun y hy =>
      Or.inl ⟨hy.1, hVS y ⟨hy.1, hy.2.1⟩, W, ν, hW, hy.2.2, hν, hH⟩⟩
  · obtain ⟨V, hV, hxV, hVS⟩ := hsheet.eventually
    refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, fun y hy => ?_⟩
    rcases hVS y ⟨hy.1, hy.2.1⟩ with h | h
    · exact Or.inl ⟨hy.1, h, W, ν, hW, hy.2.2, hν, hH⟩
    · exact Or.inr ⟨hy.1, h, W, ν, hW, hy.2.2, hν, hH, hort⟩

/-- The singular set of a closed set is closed. -/
theorem isClosed_sing {S : Set M} (hS : IsClosed S) : IsClosed (sing n S) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxS : x ∈ S := hS.closure_subset_iff.2 sdiff_subset hx
  refine ⟨hxS, fun hreg => ?_⟩
  obtain ⟨W, hW, hxW, hsub⟩ := exists_isOpen_inter_subset_reg n hreg
  obtain ⟨y, hyW, hyS, hyr⟩ := mem_closure_iff.1 hx W hW hxW
  exact hyr (hsub ⟨hyS, hyW⟩)

end Open

end FreeBoundaryYau
