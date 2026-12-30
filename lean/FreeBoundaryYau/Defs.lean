-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Imports
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Lattice

/-!
# Walls in a compact Riemannian manifold with boundary

The definitions of the introduction and of Section 2, on Mathlib's manifolds with boundary.  The
ambient manifold `M` has dimension `n + 1` and is modelled on the Euclidean half space, `∇` is
Mathlib's Levi-Civita connection, and areas are Euclidean-normalized Hausdorff measures of the
distance of `M`.  The main theorems assume `IsRiemannianManifold`, which says that this distance is
the Riemannian one.

Mathlib identifies the tangent space at `x` with the model space through the preferred chart at
`x`.  At a boundary point the vectors tangent to the boundary are those whose coordinate `0`
vanishes, and the inward vectors are those whose coordinate `0` is positive.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

/-- The Euclidean space of dimension `k`. -/
abbrev Euc (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

section Defs

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- A vector field on `M`, with no regularity required. -/
abbrev Field (n : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    Type _ :=
  ∀ x : M, TangentSpace (𝓡∂ (n + 1)) x

variable {n} in
/-- The vector field `X` is of class `C^k` on the set `W`. -/
def FieldSmoothOn [IsManifold (𝓡∂ (n + 1)) ∞ M] (k : ℕ∞ω) (X : Field n M) (W : Set M) : Prop :=
  ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent k
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) W

variable {n} in
/-- The coordinate of a tangent vector transverse to the boundary, in the preferred chart. -/
def normalCoord {x : M} (v : TangentSpace (𝓡∂ (n + 1)) x) : ℝ :=
  (show Euc (n + 1) from v) 0

variable {n} in
/-- The vector field `X` is tangent to `∂M` along `∂M`. -/
def TangentToBoundary (X : Field n M) : Prop :=
  ∀ x ∈ (𝓡∂ (n + 1)).boundary M, normalCoord (X x) = 0

/-- The tangent space of a subset `S` at `x`: the span of the tangent cone of `S` in the preferred
chart at `x`.  For a hypersurface, with or without boundary, this is its tangent plane. -/
def tangentPlane (S : Set M) (x : M) : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
  Submodule.span ℝ
    (show Set (TangentSpace (𝓡∂ (n + 1)) x) from
      tangentConeAt ℝ
        (extChartAt (𝓡∂ (n + 1)) x '' (S ∩ (extChartAt (𝓡∂ (n + 1)) x).source))
        (extChartAt (𝓡∂ (n + 1)) x x))

/-- `S` is near `x` a smoothly embedded `n`-dimensional hypersurface without boundary.  It may
touch `∂M`. -/
def IsInteriorSheet (S : Set M) (x : M) : Prop :=
  ∃ (F : Euc n → M) (W : Set M), IsOpen W ∧ F 0 = x ∧
    ContMDiffOn (𝓡 n) (𝓡∂ (n + 1)) ∞ F (Metric.ball 0 1) ∧
    (∀ y ∈ Metric.ball (0 : Euc n) 1, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y)) ∧
    IsEmbedding ((Metric.ball (0 : Euc n) 1).domRestrict F) ∧
    F '' Metric.ball 0 1 = S ∩ W

/-- `S` is near `x` a smoothly embedded `n`-dimensional hypersurface with boundary, `x` is a
boundary point of it, and its boundary lies in `∂M`. -/
def IsBoundarySheet [NeZero n] (S : Set M) (x : M) : Prop :=
  ∃ (F : EuclideanHalfSpace n → M) (B : Set (EuclideanHalfSpace n)) (W : Set M),
    IsOpen B ∧ 0 ∈ B ∧ IsOpen W ∧ F 0 = x ∧
    ContMDiffOn (𝓡∂ n) (𝓡∂ (n + 1)) ∞ F B ∧
    (∀ y ∈ B, Function.Injective (mfderiv (𝓡∂ n) (𝓡∂ (n + 1)) F y)) ∧
    IsEmbedding (B.domRestrict F) ∧
    F '' B = S ∩ W ∧
    ∀ y ∈ B, y.1 0 = 0 → F y ∈ (𝓡∂ (n + 1)).boundary M

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

variable {n} in
/-- At a point `x` of `∂M`: `v` is the inward unit normal of `∂M`. -/
def IsInwardNormal {x : M} (v : TangentSpace (𝓡∂ (n + 1)) x) : Prop :=
  ‖v‖ = 1 ∧ 0 < normalCoord v ∧
    ∀ w : TangentSpace (𝓡∂ (n + 1)) x, normalCoord w = 0 → inner ℝ v w = 0

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

variable {n} in
/-- `ν` is a unit normal field of `S` on `T`, smooth on the open set `W`. -/
structure IsUnitNormalOn (ν : Field n M) (S T W : Set M) : Prop where
  smooth : FieldSmoothOn ∞ ν W
  norm_eq : ∀ x ∈ T, ‖ν x‖ = 1
  normal : ∀ x ∈ T, ∀ v ∈ tangentPlane n S x, inner ℝ (ν x) v = 0

variable [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

variable {n} in
/-- The covariant derivative `∇_v X` of the Levi-Civita connection, for a field `X` that is differentiable at
`x`. -/
def nabla (X : Field n M) (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    TangentSpace (𝓡∂ (n + 1)) x :=
  haveI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M X x v

variable {n} in
/-- The divergence of `X` along the subspace `P` of the tangent space at `x`, for a field `X` that is
differentiable at `x`. -/
def divAlong (X : Field n M) (x : M) (P : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x)) : ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  ∑ i, inner ℝ (nabla X x (stdOrthonormalBasis ℝ P i : TangentSpace (𝓡∂ (n + 1)) x))
    (stdOrthonormalBasis ℝ P i : TangentSpace (𝓡∂ (n + 1)) x)

variable {n} in
/-- The squared norm `|A|²` of the second fundamental form `A(v, w) = ⟨∇_v ν, w⟩` on `P`, for a field `ν`
that is differentiable at `x`. -/
def secondFormSq (ν : Field n M) (x : M) (P : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x)) : ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  ∑ i, ∑ j, (inner ℝ (nabla ν x (stdOrthonormalBasis ℝ P i : TangentSpace (𝓡∂ (n + 1)) x))
    (stdOrthonormalBasis ℝ P j : TangentSpace (𝓡∂ (n + 1)) x)) ^ 2

variable {n} in
/-- The curvature `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` at `x`, for vector fields that are twice
differentiable near `x`. -/
def curvatureField (X Y Z : Field n M) (x : M) : TangentSpace (𝓡∂ (n + 1)) x :=
  nabla (fun y => nabla Z y (Y y)) x (X x) - nabla (fun y => nabla Z y (X y)) x (Y x)
    - nabla Z x (VectorField.mlieBracket (𝓡∂ (n + 1)) X Y x)

variable {n} in
/-- The Ricci curvature `Ric(v, v) = ∑ ⟨R(eᵢ, v) v, eᵢ⟩`, computed with the local extensions of
tangent vectors to smooth vector fields. -/
def ricci (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) : ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (n + 1)) x)
  ∑ i, inner ℝ (curvatureField (FiberBundle.extend (Euc (n + 1)) (e i))
    (FiberBundle.extend (Euc (n + 1)) v) (FiberBundle.extend (Euc (n + 1)) v) x) (e i)

/-- The regular interior `reg_i S`: near `x` the set `S` is a smoothly embedded hypersurface without
boundary and its mean curvature vanishes. -/
def regInterior (S : Set M) : Set M :=
  {x | x ∈ S ∧ IsInteriorSheet n S x ∧ ∃ (W : Set M) (ν : Field n M), IsOpen W ∧ x ∈ W ∧
    IsUnitNormalOn ν S (S ∩ W) W ∧ ∀ y ∈ S ∩ W, divAlong ν y (tangentPlane n S y) = 0}

/-- The regular boundary `reg_b S = ∂ reg S`: near `x` the set `S` is a smoothly embedded minimal
hypersurface with boundary in `∂M`, and it meets `∂M` orthogonally along its boundary, that is,
the inward unit normal of `∂M` is tangent to `S`. -/
def regBoundary [NeZero n] (S : Set M) : Set M :=
  {x | x ∈ S ∧ IsBoundarySheet n S x ∧ ∃ (W : Set M) (ν : Field n M), IsOpen W ∧ x ∈ W ∧
    IsUnitNormalOn ν S (S ∩ W) W ∧ (∀ y ∈ S ∩ W, divAlong ν y (tangentPlane n S y) = 0) ∧
    ∀ y ∈ S ∩ W, IsBoundarySheet n S y →
      ∃ v ∈ tangentPlane n S y, IsInwardNormal v}

/-- The regular part `reg S`. -/
def reg [NeZero n] (S : Set M) : Set M := regInterior n S ∪ regBoundary n S

/-- The singular set `Sing S`. -/
def sing [NeZero n] (S : Set M) : Set M := S \ reg n S

/-- The free boundary of `S`, the closure of `∂ reg S`. -/
def freeBoundary [NeZero n] (S : Set M) : Set M := closure (regBoundary n S)

/-- The interior touching points of `S`. -/
def touch [NeZero n] (S : Set M) : Set M := (S \ freeBoundary n S) ∩ (𝓡∂ (n + 1)).boundary M

variable [MeasurableSpace M] [BorelSpace M]

/-- The multiplicity-one varifold of `S` is free-boundary stationary: its first variation vanishes
on every `C¹` vector field that is tangent to `∂M` along `∂M`.  The first variation is the integral over the
regular part, so the definition is meant for compact `M` and for sets `S` of finite area whose singular set has
area zero.  A wall in a compact manifold has these properties. -/
def IsFreeBoundaryStationary [NeZero n] (S : Set M) : Prop :=
  ∀ X : Field n M, FieldSmoothOn 1 X univ → TangentToBoundary X →
    ∫ x in reg n S, divAlong X x (tangentPlane n S x) ∂μHE[n] = 0

/-- The length at `x` of the tangential gradient along `S` of a Lipschitz function: its pointwise
Lipschitz constant on `S`.  At a point of `reg S` where the restriction to `S` is differentiable,
hence almost everywhere, this is the norm of the gradient of the restriction. -/
def tangentialSlope (S : Set M) (φ : M → ℝ) (x : M) : ℝ :=
  (limsup (fun y => ‖φ y - φ x‖ₑ / edist y x) (𝓝[S \ {x}] x)).toReal

/-- `S` is locally free-boundary stable, as defined in the introduction of the paper: every point of `S` has a
neighborhood `W`, so small that `reg S ∩ W` is two-sided with a unit normal `ν`, on which
`∫ |∇φ|² - (|A|² + Ric(ν, ν)) φ² - ∫_∂ II(ν, ν) φ² ≥ 0`
for all Lipschitz `φ` with compact support in `reg S ∩ W`.  Here `η` extends the inward unit normal
of `∂M`, and `II(ν, ν) = -⟨∇_ν η, ν⟩`.  The functions `φ` need not vanish where `S` touches
`∂M`. -/
def IsLocallyStable [NeZero n] (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ (W : Set M) (ν η : Field n M), IsOpen W ∧ x ∈ W ∧
    (∀ y ∈ reg n S ∩ W, ∃ V, IsOpen V ∧ y ∈ V ∧ IsUnitNormalOn ν S (S ∩ V) V) ∧
    FieldSmoothOn ∞ η W ∧ (∀ y ∈ (𝓡∂ (n + 1)).boundary M ∩ W, IsInwardNormal (η y)) ∧
    ∀ φ : M → ℝ, (∃ K, LipschitzWith K φ) →
      (∃ C ⊆ reg n S ∩ W, IsCompact C ∧ ∀ y ∈ S \ C, φ y = 0) →
      0 ≤ (∫ y in reg n S, (tangentialSlope S φ y ^ 2
              - (secondFormSq ν y (tangentPlane n S y) + ricci y (ν y)) * φ y ^ 2) ∂μHE[n])
          - ∫ y in regBoundary n S, -inner ℝ (nabla η y (ν y)) (ν y) * φ y ^ 2 ∂μHE[n - 1]

/-- A **wall**: a nonempty connected closed support of a multiplicity-one free-boundary stationary
integral `n`-varifold with the regularity (W1) and the two-sided case of the stability (W2) of Section 2.  These are the
properties of `S` listed in Theorem 1.1. -/
structure IsWall [NeZero n] (S : Set M) : Prop where
  isClosed : IsClosed S
  isConnected : IsConnected S
  /-- the varifold has finite mass -/
  finite_mass : μHE[n] S < ⊤
  /-- `S` is the support of its area measure -/
  support : ∀ x ∈ S, ∀ W, IsOpen W → x ∈ W → 0 < μHE[n] (S ∩ W)
  stationary : IsFreeBoundaryStationary n S
  dim_sing : dimH (sing n S) ≤ ((n - 7 : ℕ) : ℝ≥0∞)
  discrete_sing : n = 7 → IsDiscrete (sing n S)
  /-- The paper has `n ≥ 7`.  For smaller `n`, where `n - 7` is `0` in Lean, there are no singular points. -/
  empty_sing : n < 7 → sing n S = ∅
  stable : IsLocallyStable n S

/-- The tangent space of `∂M` at a boundary point `x`. -/
def boundaryTangent (x : M) : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
  LinearMap.ker (show TangentSpace (𝓡∂ (n + 1)) x →ₗ[ℝ] ℝ from
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).toLinearMap)

/-- At a point `x` of `∂M`: the mean curvature of `∂M` with respect to the inward unit normal is positive,
`H = -div_{∂M} η > 0`, where `η` extends the inward unit normal to a smooth field near `x`. -/
def BoundaryMeanCurvaturePos (x : M) : Prop :=
  ∃ (W : Set M) (η : Field n M), IsOpen W ∧ x ∈ W ∧ FieldSmoothOn ∞ η W ∧
    (∀ y ∈ (𝓡∂ (n + 1)).boundary M ∩ W, IsInwardNormal (η y)) ∧
    0 < -divAlong η x (boundaryTangent n x)

variable (M) in
/-- `∂M` is strictly mean convex with respect to the inward unit normal. -/
def StrictlyMeanConvexBoundary : Prop :=
  ∀ x ∈ (𝓡∂ (n + 1)).boundary M, BoundaryMeanCurvaturePos n x

variable (M) in
/-- The Ricci curvature of `M` is nonnegative. -/
def RicciNonneg : Prop :=
  ∀ (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x), 0 ≤ ricci x v

end Defs

section

open Set Filter Topology Bundle Manifold InnerProductSpace

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The vector field `X` is of class `C^k` at `x`. -/
def FieldSmoothAt (k : ℕ∞ω) (X : Field n M) (x : M) : Prop :=
  ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent k
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The tangent spaces have finite dimension. -/
instance finiteDimensional_tangentSpace (x : M) : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
  inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The gradient of the smooth function `q` written in the orthonormal frame `e`. -/
def gradField (e : Fin (n + 1) → Field n M) (q : M → ℝ) : Field n M :=
  fun y => ∑ i, mvfderiv (𝓡∂ (n + 1)) q y (e i y) • e i y

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

section Functions

variable {e : Fin (n + 1) → Field n M} {V : Set M}

/-- The Hessian of the smooth function `q` in the orthonormal frame `e`: the bilinear form
`⟨∇_v (grad q), w⟩`. -/
def hess (e : Fin (n + 1) → Field n M) (q : M → ℝ) (y : M)
    (v w : TangentSpace (𝓡∂ (n + 1)) y) : ℝ :=
  inner ℝ (nabla (gradField e q) y v) w

end Functions

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- For `δ > 0`: the smooth regularized minimum of `a` and `b`. -/
def smoothMin (δ a b : ℝ) : ℝ := (a + b - √((a - b) ^ 2 + δ ^ 2)) / 2

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The Laplacian `Δ u = div (grad u)` of the smooth function `u` in the orthonormal frame `e`. -/
def laplacian (e : Fin (n + 1) → Field n M) (u : M → ℝ) (y : M) : ℝ :=
  ∑ i, hess e u y (e i y) (e i y)

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

variable (n : ℕ) [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

variable (M) in
/-- **The strict upper barrier for the distance to the boundary**: Bellettini, Li, Parise,
Sarnataro, proof of Lemma D.1, after Choe and Fraser, Lemmas 2.1 and 2.2.  If `M` is connected with nonempty
boundary, the Ricci curvature is nonnegative and the boundary is strictly mean convex, then near
every interior point `x` a smooth function `u` with gradient `G` of length one lies above the
distance to `∂M`, agrees with it at `x`, and has negative Laplacian `div G < 0` at `x`. -/
def DistanceBarrier : Prop :=
  ConnectedSpace M → ((𝓡∂ (n + 1)).boundary M).Nonempty →
  RicciNonneg n M → StrictlyMeanConvexBoundary n M → ∀ x : M, x ∉ (𝓡∂ (n + 1)).boundary M →
    ∃ (W : Set M) (u : M → ℝ) (G : Field n M), IsOpen W ∧ x ∈ W ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u W ∧ FieldSmoothOn ∞ G W ∧
      (∀ y ∈ W, ‖G y‖ = 1 ∧ ∀ v, inner ℝ (G y) v = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ) u y v) ∧
      Metric.infEDist x ((𝓡∂ (n + 1)).boundary M) = ENNReal.ofReal (u x) ∧
      (∀ y ∈ W, Metric.infEDist y ((𝓡∂ (n + 1)).boundary M) ≤ ENNReal.ofReal (u y)) ∧
      divAlong G x ⊤ < 0

end

section

/-- The trace of the matrix `a` over the hyperplane orthogonal to the unit vector `ν`. -/
def hypTrace {ι : Type*} [Fintype ι] (ν : ι → ℝ) (a : ι → ι → ℝ) : ℝ :=
  ∑ i, a i i - ∑ i, ∑ j, ν i * ν j * a i j

/-- The squared length of the part of `z` orthogonal to the unit vector `ν`. -/
def hypSq {ι : Type*} [Fintype ι] (ν z : ι → ℝ) : ℝ := ∑ i, z i ^ 2 - (∑ i, z i * ν i) ^ 2

end

section

open Set

/-- For `φ 0 = 1`, `φ s = 0` for `s ≥ 1`, and `w > 0`: the map that moves the graph of `τ₁` to the graph of `τ₂`
and is the identity above `τ₁ + w`. -/
noncomputable def collarMap {X : Type*} (τ₁ τ₂ : X → ℝ) (φ : ℝ → ℝ) (w : ℝ) (q : X × ℝ) : X × ℝ :=
  (q.1, q.2 + (τ₂ q.1 - τ₁ q.1) * φ ((q.2 - τ₁ q.1) / w))

end

section

open Set Metric

open scoped ENNReal

/-- The Hausdorff content of dimension `s > 0`. -/
noncomputable def hausdorffContent {X : Type*} [PseudoEMetricSpace X] (s : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ j, t j), ∑' j, ediam (t j) ^ s

end

section

open MeasureTheory Set Filter

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- `P` is submodular on measurable sets. -/
def IsSubmodular (P : Set X → ℝ≥0∞) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B → P (A ∩ B) + P (A ∪ B) ≤ P A + P B

/-- The functional `F ↦ P F + ∫_F f`. -/
noncomputable def energy (P : Set X → ℝ≥0∞) (f : X → ℝ≥0∞) (F : Set X) : ℝ≥0∞ :=
  P F + ∫⁻ x in F, f x ∂μ

/-- `E` minimizes `P F + ∫_F f` among the measurable sets `F` with `K ⊆ F ⊆ U`, and the minimum is finite. -/
structure IsMinimizer (P : Set X → ℝ≥0∞) (f : X → ℝ≥0∞) (K U E : Set X) : Prop where
  measurable : MeasurableSet E
  lower : K ⊆ E
  upper : E ⊆ U
  finite : energy μ P f E < ⊤
  le : ∀ F, MeasurableSet F → K ⊆ F → F ⊆ U → energy μ P f E ≤ energy μ P f F

/-- `E` is a minimizer that contains every other minimizer up to a null set. -/
structure IsMaximalMinimizer (P : Set X → ℝ≥0∞) (f : X → ℝ≥0∞) (K U E : Set X) : Prop
    extends IsMinimizer μ P f K U E where
  maximal : ∀ F, IsMinimizer μ P f K U F → μ (F \ E) = 0

variable {μ} {P : Set X → ℝ≥0∞} {f g : X → ℝ≥0∞} {K U A B : Set X}

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X}
  {P : Set X → ℝ≥0∞} {K U : Set X}

variable (μ) in
/-- The support `[E]` of a set `E` with respect to `μ`. -/
def essSupport (E : Set X) : Set X := {x | ∀ r > 0, 0 < μ (E ∩ Metric.ball x r)}

variable (μ) in
/-- The weight `c + h⁻¹ dist(x, [E])` of one step of the scheme, for `c ≥ 0`, `h > 0` and a set with nonempty
support `[E]`. -/
noncomputable def stepWeight (c h : ℝ) (E : Set X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (c + h⁻¹ * Metric.infDist x (essSupport μ E))

end

section

open Set MeasureTheory

open scoped symmDiff ENNReal

variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ]

/-- `Q` fills the difference of the boundaries of `E` and `F`: up to a null set it is the symmetric
difference of `E` with `F` or with the complement of `F`. -/
def IsFilling (E F Q : Set P) : Prop := Q =ᵐ[μ] E ∆ F ∨ Q =ᵐ[μ] E ∆ Fᶜ

end

section

/-- For a family of bounded sets: any two points of distinct sets of the family are farther apart than the
smaller one of the diameters of the two sets.  The `d`-2-admissible families of Section 4 have this property. -/
def IsSpread {P : Type*} [MetricSpace P] (F : Finset (Set P)) : Prop :=
  ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → ∀ x ∈ U, ∀ y ∈ U', min (Metric.diam U) (Metric.diam U') < dist x y

end

section

open Set MeasureTheory

variable {m : ℕ}

/-- The minimum of the coordinates. -/
noncomputable def coordMin (z : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z

/-- The mollified minimum `∫ min (z i - y i) dκ(y)`, for a probability measure `κ` with bounded support. -/
noncomputable def mollMin (κ : Measure (Fin (m + 1) → ℝ)) (z : Fin (m + 1) → ℝ) : ℝ :=
  ∫ y, coordMin (fun i => z i - y i) ∂κ

end

section

open Set Filter Topology

variable {X : Type*}

/-- The `p`-th cup power of the cocycle `(x, y) ↦ σ x + σ y`. -/
def cocyclePower (σ : X → ZMod 2) (p : ℕ) (y : Fin (p + 1) → X) : ZMod 2 :=
  ∏ i : Fin p, (σ (y i.castSucc) + σ (y i.succ))

/-- The coboundary of a cochain with values in `ℤ₂`. -/
def coboundary {p : ℕ} (c : (Fin p → X) → ZMod 2) (y : Fin (p + 1) → X) : ZMod 2 :=
  ∑ i : Fin (p + 1), c fun k => y (i.succAbove k)

/-- For a free continuous involution `τ`: the `p`-th power, `p ≥ 1`, of the class of the double cover `X → X / τ` is
zero. -/
def CupPowerVanishes [TopologicalSpace X] (τ : X → X) (p : ℕ) : Prop :=
  ∃ (σ : X → ZMod 2) (c : (Fin p → X) → ZMod 2), (∀ x, σ (τ x) = σ x + 1) ∧
    (∀ y, c (fun i => τ (y i)) = c y) ∧
    ∀ x, ∃ N ∈ 𝓝 x, ∀ y : Fin (p + 1) → X, (∀ i, y i ∈ N) → coboundary c y = cocyclePower σ p y

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- A smooth vector field of length at most one with compact support in the part of `U` in the interior
of `M`.  So the boundary of `M` is free: it does not count for the perimeter. -/
def IsTestField (U : Set M) (X : Field n M) : Prop :=
  FieldSmoothOn ∞ X univ ∧
    (∃ C ⊆ U \ (𝓡∂ (n + 1)).boundary M, IsCompact C ∧ ∀ y ∉ C, X y = 0) ∧ ∀ y, ‖X y‖ ≤ 1

/-- The divergence of a vector field that is differentiable at `x`. -/
def divergence (X : Field n M) (x : M) : ℝ := divAlong X x ⊤

variable [MeasurableSpace M] [BorelSpace M]

variable (n) in
/-- **The relative perimeter** `Per(E; U)` of a measurable set `E` in the open set `U`, or rather in the
part of `U` in the interior of `M`.  The integral of the divergence is over `E`, and the fields have compact
support in this part of `U`.  The volume must be finite on compact sets, as it is for the Riemannian distance. -/
def perimeter (E U : Set M) : ℝ≥0∞ :=
  ⨆ (X : Field n M) (_ : IsTestField U X), ENNReal.ofReal (∫ x in E, divergence X x ∂μHE[n + 1])

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **A `p`-sweepout** of the open set `U`, `p ≥ 1`, written with phases.  `X` is the double cover of the
parameter space and `τ` its deck transformation. -/
structure IsSweepout (p : ℕ) {X : Type} [MetricSpace X] (U : Set M) (τ : X → X) (E : X → Set M) :
    Prop where
  continuous_involution : Continuous τ
  involutive : ∀ x, τ (τ x) = x
  free : ∀ x, τ x ≠ x
  measurable : ∀ x, MeasurableSet (E x)
  /-- opposite points have complementary phases up to null sets -/
  odd : ∀ x, (E (τ x) ∩ U : Set M) =ᵐ[μHE[n + 1]] (U \ E x : Set M)
  /-- the family is continuous in volume -/
  continuous : ∀ x, Tendsto (fun y => (μHE[n + 1] : Measure M) (symmDiff (E y) (E x) ∩ U)) (𝓝 x) (𝓝 0)
  /-- there is no concentration of mass -/
  no_concentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ≥0∞, 0 < r ∧
    ∀ x z, perimeter n (E x) (U ∩ Metric.eball z r) ≤ ε
  /-- the `p`-th power of the class of the double cover is not zero -/
  detects : ¬ CupPowerVanishes τ p

/-- **The `p`-width** `ω_p(U)`, `p ≥ 1`: the infimum over all `p`-sweepouts of the supremum of the perimeters, with a
compact metric space of parameters. -/
def width (p : ℕ) (U : Set M) : ℝ≥0∞ :=
  sInf {c | ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X) (E : X → Set M),
    IsSweepout n p U τ E ∧ ∀ x, perimeter n (E x) U ≤ c}

/-- For `U` of finite volume: the infimum `J(U)` of the perimeters in `U` of the measurable sets that contain half
of the volume of `U`. -/
def halfPerimeter (U : Set M) : ℝ≥0∞ :=
  sInf {c | ∃ F : Set M, MeasurableSet F ∧
    (μHE[n + 1] : Measure M) (F ∩ U) = (μHE[n + 1] : Measure M) U / 2 ∧ perimeter n F U ≤ c}

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric

open scoped ContDiff ENNReal

section Label

variable {Y : Type*} [MetricSpace Y]

end Label

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [MeasurableSpace M] [BorelSpace M]

open scoped Classical in
/-- The phase `1_E` as a point of `L¹(U)`, for a measurable set `E` with finite volume in `U`.  Otherwise the
value is zero. -/
def phase (U E : Set M) : Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U) :=
  if h : MeasurableSet E ∧ (μHE[n + 1] : Measure M).restrict U E ≠ ⊤ then
    indicatorConstLp 1 h.1 h.2 (1 : ℝ) else 0

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

/-- **The regions of Proposition 5.2.**  There is a Riemannian manifold `Q` of dimension `n + 1` with an
open set `U` and two disjoint open subsets `U₁` and `U₂`, such that the `p`-width of `U₁` is at least `w`
(for `p ≥ 1`), the half-volume perimeter of `U₂` is at least `j`, and the `(p + 1)`-width of `U` is at most
`c`.  Moreover `c ≥ 0`, and `U₂` has finite volume. -/
def HasRegions (n p : ℕ) (w j c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ (Q : Type) (_ : EMetricSpace Q) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) Q)
    (_ : RiemannianBundle (fun x : Q => TangentSpace (𝓡∂ (n + 1)) x))
    (_ : IsManifold (𝓡∂ (n + 1)) ∞ Q)
    (_ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : Q => TangentSpace (𝓡∂ (n + 1)) x))
    (_ : IsRiemannianManifold (𝓡∂ (n + 1)) Q)
    (_ : MeasurableSpace Q) (_ : BorelSpace Q) (U U₁ U₂ : Set Q),
    IsOpen U ∧ IsOpen U₁ ∧ IsOpen U₂ ∧ U₁ ⊆ U ∧ U₂ ⊆ U ∧ Disjoint U₁ U₂ ∧
    (μHE[n + 1] : Measure Q) U₂ ≠ ⊤ ∧
    (1 ≤ p → ENNReal.ofReal w ≤ width n p U₁) ∧ ENNReal.ofReal j ≤ halfPerimeter n U₂ ∧
    width n (p + 1) U ≤ ENNReal.ofReal c

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

section

variable (n : ℕ) [NeZero n] (M : Type*) [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The conclusion of Theorem 1.1: `M` contains infinitely many distinct walls. -/
def InfinitelyManyWalls : Prop := {S : Set M | IsWall n S}.Infinite

variable {M} in
/-- The wall `S` is two-sided: its regular part has a continuous unit normal field. -/
def IsTwoSided (S : Set M) : Prop :=
  ∃ ν : Field n M,
    ContinuousOn (fun x => (⟨x, ν x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n S) ∧
    ∀ x ∈ reg n S, ‖ν x‖ = 1 ∧ ∀ v ∈ tangentPlane n S x, inner ℝ (ν x) v = 0

variable {M} in
open scoped Classical in
/-- The sidedness factor `d`: one for a two-sided wall and two for a one-sided wall. -/
def sidedness (S : Set M) : ℕ := if IsTwoSided n S then 1 else 2

/-- The output of Sections 2 to 5 for a chamber `U` of a manifold `N`: a finite list of walls in `U`, and the
numbers `A_c` and `b_p(c)` along a sequence of parameters `c`.  Lean knows about `U` and about these numbers
only the properties that are listed here.  The hypersurfaces `Γ_c` do not occur. -/
structure CoreWithWidths where
  /-- the good core -/
  U : Set M
  /-- the length of the list of walls.  The list can be empty or repeat a wall, and it need not contain every
  wall in `U` -/
  R : ℕ
  /-- the walls in the core -/
  wall : Fin R → Set M
  isWall : ∀ i, IsWall n (wall i)
  subset : ∀ i, wall i ⊆ U
  /-- Proposition 2.9: any two walls in the core intersect -/
  meet : ∀ i j, (wall i ∩ wall j).Nonempty
  /-- the largest area of a boundary wall of the core -/
  A₀ : ℝ
  /-- the constant of Proposition 2.9 -/
  ε₀ : ℝ
  ε₀_pos : 0 < ε₀
  /-- Proposition 2.9: the area bound -/
  area_lt : ∀ i, A₀ + 4 * ε₀ < sidedness n (wall i) * (μHE[n] (wall i)).toReal
  /-- the largest area of a component of `reg Γ_c`, along the sequence of parameters -/
  A : ℕ → ℝ
  /-- the limiting product width `b_p(c)` of Lemma 4.2, along the sequence of parameters -/
  b : ℕ → ℕ → ℝ
  b_zero : ∀ k, b k 0 = 0
  /-- the lower bound of Lemma 5.1 -/
  a₀ : ℝ
  a₀_pos : 0 < a₀
  /-- Lemma 5.1 -/
  A_mem : ∀ k, a₀ ≤ A k ∧ A k ≤ A₀ + ε₀
  /-- the regions in the proof of the lower estimate of Proposition 5.2.  The estimate itself is
  `lower_estimate` -/
  regions : ∀ k p, ∀ δ > 0, HasRegions n p (b k p - δ) (A k - δ) (b k (p + 1) + δ)
  /-- the constant of Proposition 5.2 -/
  C : ℝ
  /-- Proposition 5.2, upper estimate -/
  growth : ∀ k p, 1 ≤ p → b k p ≤ p * A k + C * (p : ℝ) ^ (1 / ((n : ℝ) + 1))
  /-- Theorem 4.5 with Lemma 2.3: a positive limit of widths is a sum of areas of disjoint walls in
  the core with integer multiplicities, which are even on one-sided walls -/
  realize : ∀ (φ : ℕ → ℕ) (p : ℕ) (w : ℝ), StrictMono φ → 1 ≤ p →
    Tendsto (fun k => b (φ k) p) atTop (𝓝 w) → 0 < w →
    ∃ m : Fin R → ℕ, w = ∑ i, (m i : ℝ) * (μHE[n] (wall i)).toReal ∧
      (∀ i, sidedness n (wall i) ∣ m i) ∧
      ∀ i j, i ≠ j → m i ≠ 0 → m j ≠ 0 → Disjoint (wall i) (wall j)

end

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

variable (n : ℕ) [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The multiplicity-one varifold of `S` is stationary in `W` for all `C¹` fields with compact
support in `W`, tangent to `∂M` or not.  As above the integral is over the regular part, for sets `S` of finite
area whose singular set has area zero. -/
def IsStationaryIn (S W : Set M) : Prop :=
  ∀ X : Field n M, FieldSmoothOn 1 X univ → (∃ C ⊆ W, IsCompact C ∧ ∀ y ∉ C, X y = 0) →
    ∫ x in reg n S, divAlong X x (tangentPlane n S x) ∂μHE[n] = 0

end

section

open MeasureTheory Set Filter Topology Polynomial

variable {Y : Type*} [MeasurableSpace Y]

/-- The set `{(y, s) | P_v (s + τ y) < 0}` in the end `Y × [0, T]`, where `P_v (s) = ∑ v_j s ^ j`. -/
def polyPhase {p : ℕ} (τ : Y → ℝ) (T : ℝ) (v : Fin (p + 1) → ℝ) : Set (Y × ℝ) :=
  {q | q.2 ∈ Icc 0 T ∧ ∑ j, v j * (q.2 + τ q.1) ^ (j : ℕ) < 0}

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Module VectorField

open scoped ContDiff

section Linear

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end Linear

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The inverse of the preferred chart at `x`, on the target of the chart. -/
def chartInv (x : M) : Euc (n + 1) → M := (extChartAt (𝓡∂ (n + 1)) x).symm

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module

open scoped ContDiff

section Functional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

end Functional

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The set `S` in the preferred chart at `x`. -/
def chartSet (x : M) (S : Set M) : Set (Euc (n + 1)) :=
  {z | z ∈ (extChartAt (𝓡∂ (n + 1)) x).target ∧ chartInv x z ∈ S}

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module

open scoped ContDiff NNReal

/-- In the chart at `x` the set `S'` lies near `x` on one side of `S`: near `x` a `C¹` function `f` with nonzero derivative at `x` vanishes in the
half space exactly on `S`, and it is nonnegative on `S'`. -/
def LiesOnOneSide {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (S S' : Set M) (x : M) : Prop :=
  ∃ N ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x x), ∃ f : Euc (n + 1) → ℝ, (∀ z ∈ N, ContDiffAt ℝ 1 f z) ∧
    fderiv ℝ f (extChartAt (𝓡∂ (n + 1)) x x) ≠ 0 ∧ (∀ z ∈ N, 0 ≤ z 0 → (z ∈ chartSet x S ↔ f z = 0)) ∧
    ∀ z ∈ N, z ∈ chartSet x S' → 0 ≤ f z

end

end FreeBoundaryYau
