-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Frame
public import FreeBoundaryYau.Estimate
public import FreeBoundaryYau.TangentPlane

/-!
# Rules for the covariant derivative and the divergence along a hyperplane
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

theorem finrank_tangentSpace (x : M) : finrank ℝ (TangentSpace (𝓡∂ (n + 1)) x) = n + 1 :=
  (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))

/-- `v ↦ ∇_v X` as a linear map. -/
def nablaL (X : Field n M) (x : M) :
    TangentSpace (𝓡∂ (n + 1)) x →ₗ[ℝ] TangentSpace (𝓡∂ (n + 1)) x :=
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M X x).toLinearMap

theorem nablaL_apply (X : Field n M) (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    nablaL X x v = nabla X x v := rfl

theorem nabla_add {X Y : Field n M} {x : M} (hX : FieldSmoothAt ∞ X x) (hY : FieldSmoothAt ∞ Y x)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    nabla (fun y => X y + Y y) x v = nabla X x v + nabla Y x v := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have h := (CovariantDerivative.leviCivitaConnection
    (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.add (x := x)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  exact congrArg (fun L => L v) h

theorem nabla_smul {f : M → ℝ} {X : Field n M} {x : M}
    (hf : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f x) (hX : FieldSmoothAt ∞ X x)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    nabla (fun y => f y • X y) x v =
      f x • nabla X x v + (mvfderiv (𝓡∂ (n + 1)) f x v) • X x := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have h := (CovariantDerivative.leviCivitaConnection
    (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.leibniz (x := x)
      (hX.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  exact congrArg (fun L => L v) h

theorem nabla_eq_zero {X : Field n M} {x : M} (h : ∀ᶠ y in 𝓝 x, X y = 0)
    (v : TangentSpace (𝓡∂ (n + 1)) x) : nabla X x v = 0 := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have h0 : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc (n + 1)))
      (fun y => (⟨y, (0 : TangentSpace (𝓡∂ (n + 1)) y)⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x :=
    mdifferentiableAt_zeroSection ..
  have hX : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc (n + 1)))
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := by
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy]
  have h1 := (CovariantDerivative.leviCivitaConnection
    (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hX h0 univ_mem h
  have h2 := (CovariantDerivative.leviCivitaConnection
    (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.zero (x := x)
  exact congrArg (fun L => L v) (h1.trans h2)

/-- An orthonormal family of `n + 1` tangent vectors as an orthonormal basis. -/
def frameBasis {x : M} {e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x} (he : Orthonormal ℝ e) :
    OrthonormalBasis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
  OrthonormalBasis.mk he
    (by rw [he.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace])])

@[simp]
theorem frameBasis_apply {x : M} {e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x}
    (he : Orthonormal ℝ e) (i : Fin (n + 1)) : frameBasis he i = e i := by
  simp [frameBasis]

/-- The divergence along a hyperplane with unit normal `ν` in an orthonormal frame. -/
theorem divAlong_eq {X : Field n M} {x : M} {e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x}
    (he : Orthonormal ℝ e) {Q : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x)}
    {ν : TangentSpace (𝓡∂ (n + 1)) x} (hν : ‖ν‖ = 1) (hQ : ∀ v ∈ Q, inner ℝ ν v = 0)
    (hfin : finrank ℝ Q = n) :
    divAlong X x Q = ∑ i, inner ℝ (nabla X x (e i)) (e i) - inner ℝ (nabla X x ν) ν := by
  have h := sum_inner_hyperplane (nablaL X x) (frameBasis he) Q hν hQ
    (by rw [hfin, finrank_tangentSpace])
  simp only [nablaL_apply, frameBasis_apply] at h
  rw [← h]
  rfl

/-- The full divergence in an orthonormal frame. -/
theorem divAlong_top {X : Field n M} {x : M} {e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x}
    (he : Orthonormal ℝ e) : divAlong X x ⊤ = ∑ i, inner ℝ (nabla X x (e i)) (e i) := by
  have h1 : divAlong X x ⊤ = LinearMap.trace ℝ _ (nablaL X x) := by
    let b := (stdOrthonormalBasis ℝ (⊤ : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x))).map
      (LinearIsometryEquiv.ofTop _ ⊤ rfl)
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
    rfl
  rw [h1, LinearMap.trace_eq_sum_inner _ (frameBasis he)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, frameBasis_apply, nablaL_apply]

/-- At a point of the regular interior the tangent plane has dimension `n`. -/
theorem finrank_tangentPlane {S : Set M} {x : M} (hx : x ∈ regInterior n S) :
    finrank ℝ (tangentPlane n S x) = n := by
  obtain ⟨-, ⟨F, W, hW, rfl, hF, hF', hFe, hFS⟩, -⟩ := hx
  have h0 : (0 : Euc n) ∈ Metric.ball (0 : Euc n) 1 := by simp
  rw [tangentPlane_eq_range n hW hF hF' hFe hFS h0,
    LinearMap.finrank_range_of_inj (hF' 0 h0)]
  exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)

end FreeBoundaryYau
