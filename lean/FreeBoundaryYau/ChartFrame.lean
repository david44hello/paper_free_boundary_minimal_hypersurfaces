-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.VolumeFinite
public import FreeBoundaryYau.Perimeter
public import FreeBoundaryYau.Contact
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant

/-!
# The divergence in a chart

At interior points the preferred chart carries a smooth orthonormal frame to `n + 1` vector fields on an open
subset of Euclidean space.  Let `δ` be their determinant.  Then `|δ|⁻¹` is the density of the volume in the
chart, and `|δ|⁻¹ div X` is the Euclidean divergence of `|δ|⁻¹ X`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module VectorField
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

section Linear

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cramer's rule for an alternating form on a basis. -/
theorem map_update_basis (f : V [⋀^Fin m]→ₗ[ℝ] ℝ) (b : Basis (Fin m) ℝ V) (i : Fin m) (v : V) :
    f (Function.update b i v) = b.repr v i * f b := by
  conv_lhs => rw [← b.sum_repr v]
  rw [f.map_update_sum]
  rw [Finset.sum_eq_single i]
  · rw [f.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro j _ hj
    rw [f.map_update_smul, f.map_update_self b hj.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem continuous_basis_det [FiniteDimensional ℝ V] (b₀ : Basis (Fin m) ℝ V) :
    Continuous fun v : Fin m → V => b₀.det v := by
  simp only [Basis.det_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact ((Finsupp.lapply i ∘ₗ b₀.repr.toLinearMap : V →ₗ[ℝ] ℝ).continuous_of_finiteDimensional).comp
    (continuous_apply j)

/-- The derivative of the determinant of `m` vectors that form a basis. -/
theorem hasFDerivAt_det {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]
    (b₀ : Basis (Fin m) ℝ V) {E : Fin m → W → V} {E' : Fin m → W →L[ℝ] V} {z : W}
    (hE : ∀ i, HasFDerivAt (E i) (E' i) z) (b : Basis (Fin m) ℝ V) (hb : ∀ i, b i = E i z) :
    ∃ L : W →L[ℝ] ℝ, HasFDerivAt (fun w => b₀.det fun i => E i w) L z ∧
      ∀ w, L w = (∑ i, b.repr (E' i w) i) * b₀.det fun i => E i z := by
  let g : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) ℝ :=
    ⟨b₀.det.toMultilinearMap, continuous_basis_det b₀⟩
  have h1 : HasFDerivAt (fun w => fun i => E i w) (ContinuousLinearMap.pi E') z :=
    hasFDerivAt_pi.2 hE
  have h2 := (g.hasFDerivAt (fun i => E i z)).comp z h1
  refine ⟨_, h2, fun w => ?_⟩
  have hbE : (fun i => E i z) = b := funext fun i => (hb i).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbE]
  exact map_update_basis b₀.det b i (E' i w)

theorem hasDerivAt_abs_inv {t : ℝ} (ht : t ≠ 0) : HasDerivAt (fun s : ℝ => |s|⁻¹) (-(|t|⁻¹ * t⁻¹)) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht).neg
    have h2 : HasDerivAt (fun s : ℝ => |s|⁻¹) (-(-(t ^ 2)⁻¹)) t := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with s hs
      rw [abs_of_neg hs, inv_neg]
    convert h2 using 1
    rw [abs_of_neg h]
    field_simp
  · have h2 : HasDerivAt (fun s : ℝ => |s|⁻¹) (-(t ^ 2)⁻¹) t := by
      refine (hasDerivAt_inv ht).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with s hs
      rw [abs_of_pos hs]
    convert h2 using 1
    rw [abs_of_pos h]
    field_simp

end Linear

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (n) in
/-- The image in the preferred chart at `x` of the interior points of its domain. -/
def chartInterior (x : M) : Set (Euc (n + 1)) :=
  (extChartAt (𝓡∂ (n + 1)) x).target ∩ interior (range (𝓡∂ (n + 1)))

theorem isOpen_chartInterior (x : M) : IsOpen (chartInterior n x) := by
  have h : chartInterior n x = (𝓡∂ (n + 1)).symm ⁻¹'
      (chartAt (EuclideanHalfSpace (n + 1)) x).target ∩ interior (range (𝓡∂ (n + 1))) := by
    rw [chartInterior, extChartAt_target, inter_assoc, inter_eq_right.2 interior_subset]
  rw [h]
  exact ((chartAt (EuclideanHalfSpace (n + 1)) x).open_target.preimage
    (𝓡∂ (n + 1)).continuous_symm).inter isOpen_interior

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

theorem contMDiffAt_chartInv {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) :
    ContMDiffAt 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) ∞ (chartInv x) z :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt
    (mem_of_superset ((isOpen_chartInterior x).mem_nhds hz) inter_subset_left)

theorem isInvertible_chartInv {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) :
    (mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡∂ (n + 1)) hz.1
  rwa [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz.2)] at h

/-- The vector field `V` in the preferred chart at `x`. -/
def pull (x : M) (V : Field n M) (z : Euc (n + 1)) : Euc (n + 1) :=
  mpullback 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) V z

theorem mfderiv_pull {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) (V : Field n M) :
    mfderiv 𝓘(ℝ, Euc (n + 1)) (𝓡∂ (n + 1)) (chartInv x) z (pull x V z) = V (chartInv x z) := by
  obtain ⟨L, hL⟩ := isInvertible_chartInv hz
  unfold pull
  rw [mpullback_apply, ← hL, ContinuousLinearMap.inverse_equiv]
  exact L.apply_symm_apply _

theorem contDiffAt_pull {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) {V : Field n M}
    (hV : FieldSmoothAt ∞ V (chartInv x z)) : ContDiffAt ℝ ∞ (pull x V) z := by
  have h := ContMDiffAt.mpullback_vectorField_preimage (m := ∞) (n := ∞) hV (contMDiffAt_chartInv hz)
    (isInvertible_chartInv hz) (by simp)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.1 h

theorem pull_mlieBracket {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) {V W : Field n M}
    (hV : FieldSmoothAt ∞ V (chartInv x z)) (hW : FieldSmoothAt ∞ W (chartInv x z)) :
    pull x (mlieBracket (𝓡∂ (n + 1)) V W) z = lieBracket ℝ (pull x V) (pull x W) z := by
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have h := mpullback_mlieBracket (n := ∞) (hV.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
    (contMDiffAt_chartInv hz) (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
  refine h.trans ?_
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun (lieBracketWithin_univ (𝕜 := ℝ) (V := pull x V) (W := pull x W)) z

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The divergence in an orthonormal frame, written with Lie brackets. -/
theorem divergence_eq_sum_bracket {U : Set M} {e : Fin (n + 1) → Field n M} (hU : IsOpen U)
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y)
    {X : Field n M} {x : M} (hx : x ∈ U) (hX : FieldSmoothAt ∞ X x) :
    divergence X x = ∑ i, inner ℝ (e i x) (mlieBracket (𝓡∂ (n + 1)) (e i) X x) := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  unfold divergence
  rw [divAlong_top (heon x hx)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : nabla X x (e i x) - nabla (e i) x (X x) = mlieBracket (𝓡∂ (n + 1)) (e i) X x :=
    (CovariantDerivative.torsion_eq_zero_iff _).1
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡∂ (n + 1)) (M := M))
      ((hesm i x hx).mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))
  have h2 : inner ℝ (nabla (e i) x (X x)) (e i x) = 0 := by
    refine inner_nabla_self (hesm i x hx) ?_ (X x)
    filter_upwards [hU.mem_nhds hx] with y hy using (heon y hy).1 i
  rw [← h1, inner_sub_right, real_inner_comm (nabla X x (e i x)), real_inner_comm (nabla (e i) x (X x)), h2,
    sub_zero]

/-- The determinant of the frame `e` in the preferred chart at `x`. -/
def frameDet (x : M) (e : Fin (n + 1) → Field n M) (z : Euc (n + 1)) : ℝ :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det fun i => pull x (e i) z

/-- The frame in the chart as a basis.  The coefficients of a field are its inner products with the frame. -/
theorem exists_basis_pull {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x)
    {e : Fin (n + 1) → Field n M} (he : Orthonormal ℝ fun i => e i (chartInv x z)) :
    ∃ b : Basis (Fin (n + 1)) ℝ (Euc (n + 1)), (∀ i, b i = pull x (e i) z) ∧
      ∀ (V : Field n M) (i : Fin (n + 1)),
        b.repr (pull x V z) i = inner ℝ (e i (chartInv x z)) (V (chartInv x z)) := by
  obtain ⟨L, hL⟩ := isInvertible_chartInv hz
  have hp : ∀ V : Field n M, pull x V z = L.symm (V (chartInv x z)) := by
    intro V
    unfold pull
    rw [mpullback_apply, ← hL, ContinuousLinearMap.inverse_equiv]
    rfl
  let b : Basis (Fin (n + 1)) ℝ (Euc (n + 1)) :=
    (frameBasis he).toBasis.map (L.symm.toLinearEquiv)
  refine ⟨b, fun i => ?_, fun V i => ?_⟩
  · rw [hp]
    change L.symm ((frameBasis he).toBasis i) = _
    rw [OrthonormalBasis.coe_toBasis, frameBasis_apply]
  · rw [hp]
    change (frameBasis he).toBasis.repr (L (L.symm (V (chartInv x z)))) i = _
    rw [L.apply_symm_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      frameBasis_apply]

theorem frameDet_ne_zero {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x)
    {e : Fin (n + 1) → Field n M} (he : Orthonormal ℝ fun i => e i (chartInv x z)) :
    frameDet x e z ≠ 0 := by
  obtain ⟨b, hb, -⟩ := exists_basis_pull hz he
  unfold frameDet
  rw [show (fun i => pull x (e i) z) = b from funext fun i => (hb i).symm]
  exact ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.isUnit_det b).ne_zero

/-- **The divergence in a chart**: `|δ|⁻¹ div X` is the Euclidean divergence of `|δ|⁻¹ X`. -/
theorem frameDet_mul_divergence {U : Set M} {e : Fin (n + 1) → Field n M} (hU : IsOpen U)
    (hesm : ∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ U, Orthonormal ℝ fun i => e i y)
    {X : Field n M} {x : M} {z : Euc (n + 1)} (hz : z ∈ chartInterior n x) (hzU : chartInv x z ∈ U)
    (hX : FieldSmoothAt ∞ X (chartInv x z)) :
    |frameDet x e z|⁻¹ * divergence X (chartInv x z) =
      ∑ k, fderiv ℝ (fun w => |frameDet x e w|⁻¹ * pull x X w k) z (EuclideanSpace.single k 1) := by
  have hdiff : ∀ {V : Field n M}, FieldSmoothAt ∞ V (chartInv x z) →
      HasFDerivAt (pull x V) (fderiv ℝ (pull x V) z) z := fun hV =>
    ((contDiffAt_pull hz hV).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨b, hb, hbr⟩ := exists_basis_pull hz (heon _ hzU)
  obtain ⟨L, hL, hLw⟩ := hasFDerivAt_det (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    (fun i => hdiff (hesm i _ hzU)) b hb
  have hδ : frameDet x e z ≠ 0 := frameDet_ne_zero hz (heon _ hzU)
  have hρ : HasFDerivAt (fun w => |frameDet x e w|⁻¹)
      ((-(|frameDet x e z|⁻¹ * (frameDet x e z)⁻¹)) • L) z :=
    (hasDerivAt_abs_inv hδ).comp_hasFDerivAt z hL
  set Y := pull x X with hYdef
  set Y' := fderiv ℝ Y z with hY'
  have hYk : ∀ k, HasFDerivAt (fun w => Y w k) ((EuclideanSpace.proj k).comp Y') z := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := Y z)).comp z (hdiff hX)
  -- the right side
  have hR : ∀ k, fderiv ℝ (fun w => |frameDet x e w|⁻¹ * Y w k) z (EuclideanSpace.single k 1) =
      |frameDet x e z|⁻¹ * Y' (EuclideanSpace.single k 1) k -
        |frameDet x e z|⁻¹ * (frameDet x e z)⁻¹ * (Y z k * L (EuclideanSpace.single k 1)) := by
    intro k
    have h1 : HasFDerivAt (fun w => |frameDet x e w|⁻¹ * Y w k) _ z := hρ.mul (hYk k)
    rw [h1.fderiv]
    have h2 : EuclideanSpace.proj (𝕜 := ℝ) k (Y' (EuclideanSpace.single k 1)) =
      Y' (EuclideanSpace.single k 1) k := rfl
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, h2]
    ring
  have hLY : ∑ k, Y z k * L (EuclideanSpace.single k 1) = L (Y z) := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (Y z)]
    simp [map_sum]
  have htr1 : LinearMap.trace ℝ _ (Y' : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) =
      ∑ k, Y' (EuclideanSpace.single k 1) k := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp
  have htr2 : LinearMap.trace ℝ _ (Y' : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) = ∑ i, b.repr (Y' (b i)) i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  -- the left side
  have hdiv : divergence X (chartInv x z) =
      ∑ i, b.repr (Y' (b i)) i - ∑ i, b.repr (fderiv ℝ (pull x (e i)) z (Y z)) i := by
    rw [divergence_eq_sum_bracket hU hesm heon hzU hX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hbr, pull_mlieBracket hz (hesm i _ hzU) hX, lieBracket_eq, map_sub, Finsupp.sub_apply, hb i]
  have hLz := hLw (Y z)
  have hLz' : L (Y z) = (∑ i, b.repr (fderiv ℝ (pull x (e i)) z (Y z)) i) * frameDet x e z := hLz
  simp only [hR]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hLY, hdiv, ← htr2, htr1, hLz']
  field_simp

end FreeBoundaryYau
