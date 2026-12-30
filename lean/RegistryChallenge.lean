-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.Diam
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.Cauchy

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

section

open Filter Topology Set

variable {ι : Type*} [Fintype ι]

/-- **Counting lemma.**  If finitely many real numbers `α i` exceed one, then there is `δ > 0`
such that every sequence in the union of their integer multiples with consecutive gaps at least
one satisfies `(1 + δ) p ≤ u p` for all large `p`. -/
theorem exists_growth {α : ι → ℝ} (hα : ∀ i, 1 < α i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℕ → ℝ,
      (∀ p, ∃ i, ∃ m : ℤ, u p = m * α i) → (∀ p, 1 ≤ u (p + 1) - u p) →
      ∀ᶠ p : ℕ in atTop, (1 + δ) * p ≤ u p := by
  sorry

/-- **Counting contradiction** (end of the proof of Theorem 1.1).  If finitely many real numbers
`α i` exceed one, no sequence in the union of their positive integer multiples has consecutive
gaps at least one and `u p / p → 1`. -/
theorem no_sequence_of_linear_growth {α : ι → ℝ} (hα : ∀ i, 1 < α i) (u : ℕ → ℝ)
    (hu : ∀ p, 1 ≤ p → ∃ i, ∃ m : ℕ, 0 < m ∧ u p = m * α i)
    (hgap : ∀ p, 1 ≤ p → 1 ≤ u (p + 1) - u p)
    (hlim : Tendsto (fun p : ℕ => u p / p) atTop (𝓝 1)) : False := by
  sorry

end

section

open Filter Topology Set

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
  sorry

/-- **Radial contradiction** (Step 4 of the proof of Theorem 2.1).  No positive function on
`(0, 1)` satisfies `f'' + (n - 1) / r * f' ≤ 0` and tends to zero at the origin, when `n > 2`. -/
theorem no_positive_radial_supersolution {n : ℝ} (hn : 2 < n) {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f₁ r) r)
    (hf₁ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f₁ (f₂ r) r)
    (hode : ∀ r ∈ Ioo (0 : ℝ) 1, f₂ r + (n - 1) / r * f₁ r ≤ 0)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) : ¬ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  sorry

end

section

open Filter Topology Set

/-- **End of the proof of Theorem 1.1.**  Let `n ≥ 1`.  `S i` are the finitely many interior walls of the core,
`area i` their areas and `d i ∈ {1, 2}` their sidedness factors.  `A k` and `b k p` are the numbers
`A_c` and `b_p(c)` along a sequence of admissible parameters `c`, with `b k 0 = 0`.  The other hypotheses
are the pairwise intersection and the area bound of Proposition 2.9, the bounds of Lemma 5.1, the two
estimates of Proposition 5.2, and the realization of positive limits by sums of areas of disjoint walls in
Theorem 4.5 with Lemma 2.3.  They contradict each other. -/
theorem no_finite_core {X ι : Type*} [Fintype ι] (S : ι → Set X) (area : ι → ℝ) (d : ι → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {A₀ ε₀ a₀ C : ℝ} (hε₀ : 0 < ε₀) (ha₀ : 0 < a₀)
    (hmeet : ∀ i j, (S i ∩ S j).Nonempty)
    (harea : ∀ i, A₀ + 4 * ε₀ < d i * area i)
    (A : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (hb0 : ∀ k, b k 0 = 0)
    (hA : ∀ k, a₀ ≤ A k ∧ A k ≤ A₀ + ε₀)
    (hlow : ∀ k p, A k ≤ b k (p + 1) - b k p)
    (hupp : ∀ k p, 1 ≤ p → b k p ≤ p * A k + C * (p : ℝ) ^ (1 / ((n : ℝ) + 1)))
    (hreal : ∀ (φ : ℕ → ℕ) (p : ℕ) (w : ℝ), StrictMono φ → 1 ≤ p →
      Tendsto (fun k => b (φ k) p) atTop (𝓝 w) → 0 < w →
      ∃ m : ι → ℕ, w = ∑ i, (m i : ℝ) * area i ∧ (∀ i, d i ∣ m i) ∧
        ∀ i j, i ≠ j → m i ≠ 0 → m j ≠ 0 → Disjoint (S i) (S j)) : False := by
  sorry

end

section

open MeasureTheory Set Filter

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

variable {μ} {P : Set X → ℝ≥0∞} {f g : X → ℝ≥0∞} {K U A B : Set X}

universe u

variable {X : Type u} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X}
  {P : Set X → ℝ≥0∞} {K U : Set X}

/-- **The ordered scheme.**  Let `P` be submodular.  Let `E 0` minimize for the constant `c₀`, let `E (i + 1)` be
the maximal minimizer for the weight `c + h⁻¹ dist(x, [E i])` with `h > 0`, and let `Ehat` be the maximal
minimizer for the constant `c`, `0 ≤ c < c₀`.  Then the sets `E i` increase, and all of them lie in `Ehat`, up
to null sets.  The hypothesis `hne` says that the support of `E 0` is nonempty, so that the distance to it is
meaningful. -/
theorem ordered_scheme (hP : IsSubmodular P) {c₀ c h : ℝ} (hc : 0 ≤ c) (hcc : c < c₀) (hh : 0 < h)
    {E : ℕ → Set X} {Ehat : Set X} (hne : (essSupport μ (E 0)).Nonempty)
    (h0 : IsMinimizer μ P (fun _ => ENNReal.ofReal c₀) K U (E 0))
    (hstep : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c h (E i)) K U (E (i + 1)))
    (hhat : IsMaximalMinimizer μ P (fun _ => ENNReal.ofReal c) K U Ehat) (i : ℕ) :
    μ (E i \ E (i + 1)) = 0 ∧ μ (E i \ Ehat) = 0 := by
  sorry

/-- Let `P` be submodular.  The scheme increases in the step size `h` and decreases in the constant `c`: for
two schemes with the same first set, which minimizes for `c₀` and has nonempty support, and with
`0 ≤ c ≤ c' < c₀` and `0 < h' ≤ h`, the set `E' i` for `c'` and `h'` lies in `E i` up to a null set. -/
theorem ordered_scheme_mono (hP : IsSubmodular P) {c₀ c c' h h' : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c')
    (hc' : c' < c₀) (hh' : 0 < h') (hhh' : h' ≤ h) {E E' : ℕ → Set X}
    (hne : (essSupport μ (E 0)).Nonempty) (h0 : E' 0 = E 0)
    (hmin : IsMinimizer μ P (fun _ => ENNReal.ofReal c₀) K U (E 0))
    (hstep : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c h (E i)) K U (E (i + 1)))
    (hstep' : ∀ i, IsMaximalMinimizer μ P (stepWeight μ c' h' (E' i)) K U (E' (i + 1))) (i : ℕ) :
    μ (E' i \ E i) = 0 := by
  sorry

end

section

open MeasureTheory Set Filter Topology

open scoped ENNReal

/-- **Lower volume density.**  Let `C > 0`, and let `v` be nondecreasing on `[0, s₀]` with `v 0 ≥ 0`.  If `v` is
positive on `(0, s₀]` and satisfies the inequality `v ^ (n / (n + 1)) ≤ C v'` almost everywhere, then
`(s / ((n + 1) C)) ^ (n + 1) ≤ v s` on `[0, s₀]`. -/
theorem volume_growth {v : ℝ → ℝ} {s₀ C : ℝ} {n : ℕ} (hC : 0 < C)
    (hmono : MonotoneOn v (Icc 0 s₀)) (h0 : 0 ≤ v 0) (hpos : ∀ s ∈ Ioc 0 s₀, 0 < v s)
    (hineq : ∀ᵐ s, s ∈ Ioo 0 s₀ → v s ^ ((n : ℝ) / (n + 1)) ≤ C * deriv v s) :
    ∀ s ∈ Icc 0 s₀, (s / ((n + 1) * C)) ^ (n + 1) ≤ v s := by
  sorry

/-- **The step-size bound.**  Let `s₀, c, h > 0` and `R ≥ 0`, and let `v` be nondecreasing on `[0, s₀]` with
`v 0 ≥ 0`.  If `R / (2 h) * v ≤ v'` almost everywhere, `c s ^ (n + 1) ≤ v s` on `[0, s₀]` and
`v s₀ ≤ C₀ s₀ ^ (n + 1)`, then `R s₀ ≤ (2 ^ (n + 3) C₀ / c) h`. -/
theorem step_size_bound {v : ℝ → ℝ} {s₀ c C₀ R h : ℝ} {n : ℕ} (hs₀ : 0 < s₀) (hc : 0 < c)
    (hR : 0 ≤ R) (hh : 0 < h) (hmono : MonotoneOn v (Icc 0 s₀)) (h0 : 0 ≤ v 0)
    (hlow : ∀ s ∈ Icc 0 s₀, c * s ^ (n + 1) ≤ v s) (hupp : v s₀ ≤ C₀ * s₀ ^ (n + 1))
    (hineq : ∀ᵐ s, s ∈ Ioo 0 s₀ → R / (2 * h) * v s ≤ deriv v s) :
    R * s₀ ≤ 2 ^ (n + 3) * C₀ / c * h := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

section Param

variable {n : ℕ}

end Param

section Open

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] [NeZero n]

/-- The singular set of a closed set is closed. -/
theorem isClosed_sing {S : Set M} (hS : IsClosed S) : IsClosed (sing n S) := by
  sorry

end Open

end

section

open Set Filter Topology Bundle Manifold

open scoped ContDiff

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
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Module

open scoped ContDiff ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

variable [MeasurableSpace M] [BorelSpace M]

/-- **The contact argument.**  Let `S` be closed with finite area and with a singular set of area zero,
and let `x` be in the support of its area.  Let `S` be stationary for all fields with compact support in `W`,
and let all regular points in `W` be interior ones.  Let `w` be a smooth function on an open set `U ⊆ W`
around `x` with gradient `Z ≠ 0` at `x`, and `w ≥ w x` on `S ∩ U`.  Then the trace of `∇ Z` over the
hyperplane orthogonal to `Z x` is not negative. -/
theorem not_touching {S W U : Set M} {x : M} (hS : IsClosed S) (hfin : μHE[n] S < ⊤)
    (hsupp : ∀ V, IsOpen V → x ∈ V → 0 < μHE[n] (S ∩ V)) (hsing : μHE[n] (sing n S) = 0)
    (hst : IsStationaryIn n S W) (hreg : reg n S ∩ W ⊆ regInterior n S) (hU : IsOpen U)
    (hxU : x ∈ U) (hUW : U ⊆ W) {w : M → ℝ} {Z : Field n M}
    (hw : ∀ y ∈ U, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w y) (hZ : ∀ y ∈ U, FieldSmoothAt ∞ Z y)
    (hgrad : ∀ y ∈ U, ∀ v, inner ℝ (Z y) v = mvfderiv (𝓡∂ (n + 1)) w y v) (hZ0 : Z x ≠ 0)
    (hside : ∀ y ∈ S ∩ U, w x ≤ w y)
    (hneg : ‖Z x‖ ^ 2 * divAlong Z x ⊤ - inner ℝ (nabla Z x (Z x)) (Z x) < 0) : False := by
  sorry

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **No regular interior touching point**: a regular interior point of `S` does not lie on `∂M` where the mean
curvature of `∂M` is positive. -/
theorem notMem_boundary_of_regInterior {S : Set M} {x : M} (hx : x ∈ regInterior n S)
    (hpos : BoundaryMeanCurvaturePos n x) : x ∉ (𝓡∂ (n + 1)).boundary M := by
  sorry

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

/-- **Corollary 1.2, no interior touching.**  Let `M` be compact of dimension `n + 1 ≥ 8` with strictly mean
convex boundary.  Then no wall has an interior touching point.  This part uses no outside result. -/
theorem touch_eq_empty [CompactSpace M] [IsRiemannianManifold (𝓡∂ (n + 1)) M] (hn : 7 ≤ n)
    (hconv : StrictlyMeanConvexBoundary n M) {S : Set M} (hS : IsWall n S) : touch n S = ∅ := by
  sorry

/-- **A wall meets the boundary exactly in its free boundary**, as the abstract and the remark after
Corollary 1.2 say.  Let `M` be compact of dimension `n + 1 ≥ 8` with strictly mean convex boundary.  Then
`S ∩ ∂M` is the free boundary of the wall `S`, the closure of its regular boundary. -/
theorem inter_boundary_eq_freeBoundary [CompactSpace M] [IsRiemannianManifold (𝓡∂ (n + 1)) M] (hn : 7 ≤ n)
    (hconv : StrictlyMeanConvexBoundary n M) {S : Set M} (hS : IsWall n S) :
    S ∩ (𝓡∂ (n + 1)).boundary M = freeBoundary n S := by
  sorry

/-- **Corollary 1.2, nonempty free boundary.**  Let `M` be compact and connected of dimension `n + 1 ≥ 8`, with
nonempty strictly mean convex boundary and nonnegative Ricci curvature.  Assume the cited barrier
`DistanceBarrier`.  Then every wall has a nonempty free boundary. -/
theorem freeBoundary_nonempty [CompactSpace M] [ConnectedSpace M]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M]
    (hbd : ((𝓡∂ (n + 1)).boundary M).Nonempty) (hn : 7 ≤ n) (hbar : DistanceBarrier n M) (hric : RicciNonneg n M)
    (hconv : StrictlyMeanConvexBoundary n M) {S : Set M} (hS : IsWall n S) :
    (freeBoundary n S).Nonempty := by
  sorry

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

end

universe u

/-- **Last step of the proof of Theorem 1.1.**  Let `M` be compact of dimension `n + 1 ≥ 8`.  Suppose
that finiteness of the set of walls of `M` yields a compact manifold `N`, in the paper a finite cover of `M`,
with a core and widths as in Sections 2 to 5 (`CoreWithWidths`).  Then `M` contains infinitely many walls. -/
theorem infinitelyManyWalls_of_coreWithWidths (n : ℕ) [NeZero n] (_hn : 7 ≤ n) (M : Type u)
    [EMetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]
    (hcore : {S : Set M | IsWall n S}.Finite →
      ∃ (N : Type u) (_ : EMetricSpace N) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) N)
        (_ : RiemannianBundle (fun x : N => TangentSpace (𝓡∂ (n + 1)) x))
        (_ : IsManifold (𝓡∂ (n + 1)) ∞ N)
        (_ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
          (fun x : N => TangentSpace (𝓡∂ (n + 1)) x))
        (_ : IsRiemannianManifold (𝓡∂ (n + 1)) N)
        (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : CompactSpace N),
        Nonempty (CoreWithWidths n N)) :
    InfinitelyManyWalls n M := by
  sorry

/-- **Corollary 1.2.**  Assume the cited barrier `DistanceBarrier`.  Let `M` be compact and connected of
dimension `n + 1 ≥ 8`, with nonempty boundary, nonnegative Ricci curvature and strictly mean convex boundary.
Then every wall has a nonempty free boundary and no interior touching point.  If `M` contains infinitely many
walls, as Theorem 1.1 asserts, then it contains infinitely many walls of this kind. -/
theorem corollary_1_2 (n : ℕ) [NeZero n] (M : Type u) [EMetricSpace M] [CompactSpace M]
    [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]
    (hn : 7 ≤ n) (hbd : ((𝓡∂ (n + 1)).boundary M).Nonempty)
    (hbar : DistanceBarrier n M) (hric : RicciNonneg n M)
    (hconv : StrictlyMeanConvexBoundary n M) :
    (∀ S : Set M, IsWall n S → touch n S = ∅ ∧ (freeBoundary n S).Nonempty) ∧
      (InfinitelyManyWalls n M →
        {S : Set M | IsWall n S ∧ touch n S = ∅ ∧ (freeBoundary n S).Nonempty}.Infinite) := by
  sorry

end

section

open Set Topology

/-- **Step 3 of Lemma 4.4.**  A continuous function with a local minimum at every point of a nonempty
locally compact second countable Hausdorff space is constant on a nonempty open set. -/
theorem exists_isOpen_eq_const {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] [LocallyCompactSpace X] [Nonempty X] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ x, IsLocalMin f x) :
    ∃ (s : ℝ) (W : Set X), IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, f x = s := by
  sorry

/-- **Step 4 of Lemma 4.4.**  Let `T, c > 0`, and let `f` be twice differentiable on `[-T, T]` with `f 0 = 0` and
`f'' ≤ -c`.  Then in one of the two directions `f` is strictly decreasing and falls to at most `-c T² / 2`. -/
theorem exists_sign_drop {f f' f'' : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (h0 : f 0 = 0)
    (hf : ∀ s ∈ Icc (-T) T, HasDerivWithinAt f (f' s) (Icc (-T) T) s)
    (hf' : ∀ s ∈ Icc (-T) T, HasDerivWithinAt f' (f'' s) (Icc (-T) T) s)
    (hneg : ∀ s ∈ Icc (-T) T, f'' s ≤ -c) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictAntiOn (fun s => f (σ * s)) (Icc 0 T) ∧
      f (σ * T) ≤ -(c * T ^ 2 / 2) := by
  sorry

end

section

open Module

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end

/-- **The divergence of the spherical gradient field.**  Let `η` be differentiable at `|x|`, and let
`X(x) = η(|x|) (e - ⟨x, e⟩ / |x|² x)`.  Along a subspace `P` that contains `x ≠ 0` its divergence is
`- (dim P - 1) η(|x|) ⟨x, e⟩ / |x|²`.  So it has a sign where `⟨x, e⟩` has one, if `η > 0` and `dim P ≥ 2`. -/
theorem sum_inner_fderiv_cone_field {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {η : ℝ → ℝ} (e : E) {x : E} (hx : x ≠ 0)
    (hη : DifferentiableAt ℝ η ‖x‖) (P : Submodule ℝ E) (hxP : x ∈ P) :
    ∑ i, inner ℝ (fderiv ℝ (fun y : E => η ‖y‖ • (e - (inner ℝ y e / ‖y‖ ^ 2) • y)) x
        (stdOrthonormalBasis ℝ P i : E)) (stdOrthonormalBasis ℝ P i : E) =
      -((finrank ℝ P : ℝ) - 1) * η ‖x‖ * (inner ℝ x e / ‖x‖ ^ 2) := by
  sorry

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **The divergence under a conformal change.**  Let `g₂ = exp (2 Φ) g₁` be two smooth metrics.  For
every smooth field `X` and every subspace `T` of the tangent space at `x`,
`div_T X` for `g₂` equals `div_T X` for `g₁` plus `dim T · X(Φ)`. -/
theorem divAlong_conformal (B₁ B₂ : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x))
    (h₁ : letI := B₁; IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x))
    (h₂ : letI := B₂; IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)) {Φ : M → ℝ}
    (hΦ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ Φ)
    (hconf : ∀ (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x),
      (letI := B₂; inner ℝ v w) = Real.exp (2 * Φ x) * (letI := B₁; inner ℝ v w)) {X : Field n M}
    {x : M} (hX : FieldSmoothAt ∞ X x) (T : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x)) :
    (letI := B₂; letI := h₂; divAlong X x T) =
      (letI := B₁; letI := h₁; divAlong X x T) +
        finrank ℝ T * mvfderiv (𝓡∂ (n + 1)) Φ x (X x) := by
  sorry

/-- **The mean curvature under a conformal change.**  Let `g₂ = exp (2 Φ) g₁` and let the smooth field `ν` be
orthogonal to `T` at `x`.  The divergence of `exp (- Φ) ν` along `T` for `g₂` is
`exp (- Φ) (div_T ν + dim T · dΦ(ν))`.  If `ν` is a unit normal field for `g₁`, then `exp (- Φ) ν` is one for
`g₂`.  This remark is clear and not a part of the statement. -/
theorem divAlong_normal_conformal
    (B₁ B₂ : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x))
    (h₁ : letI := B₁; IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x))
    (h₂ : letI := B₂; IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)) {Φ : M → ℝ}
    (hΦ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ Φ)
    (hconf : ∀ (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x),
      (letI := B₂; inner ℝ v w) = Real.exp (2 * Φ x) * (letI := B₁; inner ℝ v w)) {ν : Field n M}
    {x : M} (hν : FieldSmoothAt ∞ ν x) (T : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x))
    (hT : ∀ v ∈ T, (letI := B₁; inner ℝ (ν x) v) = (0 : ℝ)) :
    (letI := B₂; letI := h₂; divAlong (fun y => Real.exp (-Φ y) • ν y) x T) =
      Real.exp (-Φ x) * ((letI := B₁; letI := h₁; divAlong ν x T) +
        finrank ℝ T * mvfderiv (𝓡∂ (n + 1)) Φ x (ν x)) := by
  sorry

end

section

open Set

/-- **Injectivity extends across the free face.**  Let `N` be Hausdorff and let `p : N → M` be a local
homeomorphism, for example a covering map of manifolds with boundary, and let the dense set `D'` of `M` be the
interior.  If `p` is injective on the interior points of an open set `U`, then it is injective on `U`. -/
theorem injOn_of_injOn_interior {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] [T2Space N]
    {p : N → M} (hp : IsLocalHomeomorph p) {D' : Set M} (hD' : Dense D') {U : Set N} (hU : IsOpen U)
    (hinj : InjOn p (U ∩ p ⁻¹' D')) : InjOn p U := by
  sorry

/-- **A phase that never takes half of the volume selects a sheet.**  Let `p : Y → X` be a double
cover with involution `τ`, and let `f` be a continuous function, the volume of the phase in a fixed
region of volume `V`, with `f (τ y) = V - f y`.  If `f` never equals `V / 2`, then `p` has a
continuous section. -/
theorem exists_continuous_section {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {p : Y → X}
    (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p) {τ : Y → Y}
    (hτ : ∀ y, p (τ y) = p y) (hfib : ∀ y y', p y = p y' → y' = y ∨ y' = τ y) {f : Y → ℝ}
    (hf : Continuous f) {V : ℝ} (hanti : ∀ y, f (τ y) = V - f y) (hne : ∀ y, f y ≠ V / 2) :
    ∃ s : X → Y, Continuous s ∧ (∀ x, p (s x) = x) ∧ ∀ x, f (s x) < V / 2 := by
  sorry

end

section

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- **The trace-free Kato inequality**: `|Å(v)|² ≤ (n - 1) / n |Å|²` for a unit vector `v` and a symmetric linear
map `Å` with trace zero.  Here `|Å|² = ∑ |Å(b_i)|²` is the Hilbert-Schmidt norm. -/
theorem norm_sq_le_of_trace_eq_zero (b : OrthonormalBasis (Fin n) ℝ E) {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) (htr : LinearMap.trace ℝ E T = 0) {v : E} (hv : ‖v‖ = 1) :
    ‖T v‖ ^ 2 ≤ ((n : ℝ) - 1) / n * ∑ i, ‖T (b i)‖ ^ 2 := by
  sorry

/-- **The Kato-Young inequality for constant mean curvature** `H`, the trace of the symmetric linear map `T`, for a
unit vector `v` and every `γ > 0`, with the Hilbert-Schmidt norm of `T`. -/
theorem norm_sq_le_of_trace (b : OrthonormalBasis (Fin n) ℝ E) {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : 0 < γ) :
    ‖T v‖ ^ 2 ≤ (1 + γ) * (((n : ℝ) - 1) / n) * ∑ i, ‖T (b i)‖ ^ 2 +
      (1 + γ⁻¹) / n ^ 2 * LinearMap.trace ℝ E T ^ 2 := by
  sorry

/-- **The coefficient of `|A|²` in the Caccioppoli inequality.**  Let `n ≥ 1`.  With `α = 1 / (8 n)` and
`γ = 1 / (32 n (1 + α))` the coefficient `(1 + α) / n - k g - α g² - 4 (1 + α) γ` has a positive lower
bound for `0 ≤ g ≤ 1` and `0 ≤ k ≤ 1 / (4 n)`. -/
theorem caccioppoli_coefficient (hn : 1 ≤ n) {α γ k g : ℝ} (hα : α = 1 / (8 * n))
    (hγ : γ = 1 / (32 * n * (1 + α))) (hk : 0 ≤ k) (hk' : k ≤ 1 / (4 * n)) (hg : 0 ≤ g)
    (hg' : g ≤ 1) :
    1 / (2 * (n : ℝ)) + 1 / (8 * n ^ 2) ≤ (1 + α) / n - k * g - α * g ^ 2 - 4 * (1 + α) * γ := by
  sorry

/-- The combination of the stability inequality with the Kato-Young inequality, for `n ≥ 1`, `0 < γ ≤ 1` and
`0 ≤ g ≤ 1`: `(1 - γ) (1 - g²) - (1 + γ (1 - g²)) (1 + γ) (n - 1) / n - γ g² ≥ 1 / n - g² - 4 γ`. -/
theorem stability_kato_combination (hn : 1 ≤ n) {γ g : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hg : 0 ≤ g)
    (hg' : g ≤ 1) :
    1 / (n : ℝ) - g ^ 2 - 4 * γ ≤ (1 - γ) * (1 - g ^ 2)
      - (1 + γ * (1 - g ^ 2)) * (1 + γ) * (((n : ℝ) - 1) / n) - γ * g ^ 2 := by
  sorry

end

section

open Set MeasureTheory

/-- **The inner strip and Stage 1.**  Under the bounds below for the coefficients the exponential weight absorbs
the mixed terms, and the expression for the divergence is at most `- (c / 4) F`. -/
theorem divergence_le_of_weight {n : ℕ} {c D F K C₀ e₁ e₂ d z k k' q φ : ℝ} (hc : 0 < c)
    (hF : 0 ≤ F) (hz : 0 ≤ z) (hz' : z ≤ 1) (hD : K + 4 * C₀ ^ 2 / c ≤ D) (hD0 : 0 ≤ D)
    (hd : d ≤ -(3 / 4) * c + e₁) (hk : |k| ≤ K) (hk' : |k'| ≤ C₀) (hq : D * |q| ≤ e₂)
    (hφ : n * |φ| ≤ c / 4) (he : e₁ + e₂ ≤ c / 8) :
    F * d + (-D * F - F * k) * z ^ 2 - -D * F * (z * √(1 - z ^ 2)) * q
      - F * (z * √(1 - z ^ 2)) * k' + n * (F * φ) ≤ -(c / 4) * F := by
  sorry

/-- **Stage 2 and the warped tail.**  The divergence there is `- ψ' (n - z²) F`.  If `ψ' ≥ κ ≥ 0`, `F ≥ 0`,
`0 ≤ z ≤ 1` and `n ≥ 1`, this expression is at most `- κ (n - 1) F`. -/
theorem divergence_le_of_warped {n : ℕ} {κ ψ' F z : ℝ} (hκ : 0 ≤ κ) (hψ : κ ≤ ψ') (hF : 0 ≤ F)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hn : 1 ≤ n) :
    -(ψ' * (n - z ^ 2)) * F ≤ -(κ * (n - 1)) * F := by
  sorry

/-- **The mass estimate.**  Let `μ` be the mass measure of the limit, `ξ ≥ 0` the cutoff that is one on
`Q`, `b ≤ - κ` with `κ ≥ 0` the divergence without the derivative of the cutoff, and `g` the term with this
derivative, which is zero outside `B` and at most `C` on `B`.  Let `ξ b` and `g` be integrable.  If the first variation `∫ (ξ b + g)` is at least
`- e`, then `κ μ(Q) ≤ C μ(B) + e`. -/
theorem mass_le_of_first_variation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {Q B : Set X} (hQ : MeasurableSet Q) (hB : MeasurableSet B) {ξ b g : X → ℝ}
    {κ C e : ℝ} (hξ0 : ∀ x, 0 ≤ ξ x) (hξ : ∀ x ∈ Q, ξ x = 1) (hκ : 0 ≤ κ) (hb : ∀ x, b x ≤ -κ)
    (hg : ∀ x ∈ B, g x ≤ C) (hg0 : ∀ x ∉ B, g x = 0)
    (hint : Integrable (fun x => ξ x * b x) μ) (hint' : Integrable g μ)
    (hfirst : -e ≤ ∫ x, (ξ x * b x + g x) ∂μ) :
    κ * (μ Q).toReal ≤ C * (μ B).toReal + e := by
  sorry

end

section

open Filter

/-- Let `C ≥ 1`.  Suppose that for every family of `K` intervals `(a i, b i)` in `(0, r)` with `C b_{i'} < a_i` for
`i < i'`, and for all large `j`, at least one interval is good for `j`.  Then a subsequence and a
radius `r₀` exist such that every interval in `(0, r₀)` is good for all large members of the
subsequence. -/
theorem exists_good_subsequence {K : ℕ} {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C)
    {Good : ℕ → ℝ → ℝ → Prop}
    (h : ∀ a b : Fin K → ℝ, (∀ i, 0 < a i ∧ a i < b i ∧ b i < r) →
      (∀ i i', i < i' → C * b i' < a i) → ∀ᶠ j in atTop, ∃ i, Good j (a i) (b i)) :
    ∃ (r₀ : ℝ) (φ : ℕ → ℕ), 0 < r₀ ∧ r₀ ≤ r ∧ StrictMono φ ∧
      ∀ a b, 0 < a → a < b → b < r₀ → ∀ᶠ k in atTop, Good (φ k) a b := by
  sorry

/-- Let `ρ k x` be the good radius of the `k`-th slice at the point `x`.  Suppose that for any `N`
distinct points a positive number bounds from below the good radius at one of them, for all large
`k`.  Then along a subsequence the good radii stay away from zero at all points outside a set with
fewer than `N` elements. -/
theorem exists_finite_exceptional_set {X : Type*} {N : ℕ} {ρ : ℕ → X → ℝ}
    (h : ∀ x : Fin N → X, Function.Injective x →
      ∃ s, 0 < s ∧ ∀ᶠ k in atTop, ∃ i, s ≤ ρ k (x i)) :
    ∃ (φ : ℕ → ℕ) (E : Finset X), StrictMono φ ∧ E.card < N ∧
      ∀ x ∉ E, ∃ s, 0 < s ∧ ∀ᶠ k in atTop, s ≤ ρ (φ k) x := by
  sorry

end

section

open Set MeasureTheory

open scoped symmDiff ENNReal

variable {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ]

/-- **The small filling.**  Let `E` and `F` be measurable sets in a space of finite measure.  One of the two
fillings has at most half of the total volume, and two fillings with less than half of the volume agree up to
a null set. -/
theorem exists_small_filling {E F : Set P} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∃ Q, MeasurableSet Q ∧ IsFilling μ E F Q ∧ 2 * μ Q ≤ μ univ) ∧
      ∀ Q Q', IsFilling μ E F Q → IsFilling μ E F Q' → 2 * μ Q < μ univ → 2 * μ Q' < μ univ →
        Q =ᵐ[μ] Q' := by
  sorry

/-- **The fillings around a cell cancel.**  In a space of finite measure let `Q₁, …, Q₄` be fillings along the
four edges of a two-dimensional cell with measurable sets at its vertices, each with less than a quarter of the
volume.  Then their mod 2 sum is null. -/
theorem symmDiff_fillings_ae_empty {E₀ E₁ E₂ E₃ Q₁ Q₂ Q₃ Q₄ : Set P} (h₀ : MeasurableSet E₀)
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (h₃ : MeasurableSet E₃)
    (q₁ : IsFilling μ E₀ E₁ Q₁) (q₂ : IsFilling μ E₁ E₂ Q₂) (q₃ : IsFilling μ E₂ E₃ Q₃)
    (q₄ : IsFilling μ E₃ E₀ Q₄) (s₁ : 4 * μ Q₁ < μ univ) (s₂ : 4 * μ Q₂ < μ univ)
    (s₃ : 4 * μ Q₃ < μ univ) (s₄ : 4 * μ Q₄ < μ univ) : μ (Q₁ ∆ Q₂ ∆ Q₃ ∆ Q₄) = 0 := by
  sorry

end

section

open Set Manifold Filter

open scoped ContDiff Topology

/-- **The exterior is invariant.**  Let `u` be a function that is differentiable on the open set `V`, for
example the signed distance to the boundary on a collar, and let `X` be a vector field with `X u ≤ C u` at the
points of `V` where `u ≥ 0`, as for a field that points outward.  An integral curve of `X` for the times
`0 ≤ t ≤ τ` in `V` that starts in `{u ≤ 0}` stays there. -/
theorem nonpos_of_isMIntegralCurve {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {V : Set M} (hV : IsOpen V) {u : M → ℝ} (hu : MDifferentiableOn I 𝓘(ℝ) u V)
    {X : ∀ p : M, TangentSpace I p} {C : ℝ}
    (hX : ∀ p ∈ V, 0 ≤ u p → mvfderiv I u p (X p) ≤ C * u p) {γ : ℝ → M} {τ : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Icc 0 τ)) (hγV : ∀ t ∈ Icc 0 τ, γ t ∈ V) (h0 : u (γ 0) ≤ 0) :
    ∀ t ∈ Icc 0 τ, u (γ t) ≤ 0 := by
  sorry

end

section

open Set MeasureTheory Filter

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Homogeneity from the first variation.**  Let `μ` be a locally finite measure with
`∫ (n f + ⟨x, ∇ f⟩) dμ = 0` for all `C¹` functions `f` with compact support in the annulus
`a < |x| < b`.  Then `s ^ n ∫ f (s x) dμ = ∫ f dμ` for `s ≥ 1`, as long as the support of the rescaled
functions `f (t x)`, `1 ≤ t ≤ s`, stays in the annulus. -/
theorem integral_comp_smul_of_radial (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {n : ℕ} {a b : ℝ}
    (ha : 0 < a)
    (h : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b} →
      ∫ x, (n * f x + fderiv ℝ f x x) ∂μ = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {s : ℝ} (hs : 1 ≤ s)
    (hsupp : ∀ t ∈ Icc 1 s, tsupport (fun x => f (t • x)) ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b}) :
    s ^ n * ∫ x, f (s • x) ∂μ = ∫ x, f x ∂μ := by
  sorry

/-- **Two vertices.**  If `μ` scales with degree `n` about `0` and about `e`, then it is invariant
under the translation by `t e` for every real `t`. -/
theorem map_add_smul_eq_of_two_vertices (μ : Measure E) {n : ℕ} {e : E}
    (h0 : ∀ (r : ℝ) (A : Set E), 0 < r → MeasurableSet A →
      μ ((fun x => r • x) '' A) = ENNReal.ofReal (r ^ n) * μ A)
    (he : ∀ (r : ℝ) (A : Set E), 0 < r → MeasurableSet A →
      μ ((fun x => e + r • (x - e)) '' A) = ENNReal.ofReal (r ^ n) * μ A) (t : ℝ) {A : Set E}
    (hA : MeasurableSet A) : μ ((fun x => x + t • e) '' A) = μ A := by
  sorry

end

section

open Set MeasureTheory

/-- **The bisection of cells stops.**  A finite measure without atoms on a compact space gives small
mass to all sets of small diameter. -/
theorem exists_diam_measure_le {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] {β : ENNReal} (hβ : 0 < β) :
    ∃ h : ℝ, 0 < h ∧ ∀ s : Set X, Metric.diam s ≤ h → μ s ≤ β := by
  sorry

/-- **The order of the cells.**  The masses `a i` in the cells are replaced one after the other by `b i`.  In some
order the total mass never exceeds the larger one of the first and the last total mass.  The proof takes first
the cells with `b i ≤ a i` and then the others. -/
theorem exists_order_of_cells {N : ℕ} (a b : Fin N → ℝ) :
    ∃ e : Equiv.Perm (Fin N), ∀ k : ℕ,
      ∑ i : Fin N, (if (i : ℕ) < k then b (e i) else a (e i)) ≤ max (∑ i, a i) (∑ i, b i) := by
  sorry

end

section

open Set Metric Filter Topology

/-- A compact totally disconnected set has a partition into finitely many small compact pieces with
disjoint neighborhoods, each of them contained in a ball of radius `ε₀`. -/
theorem exists_disjoint_neighborhoods {X : Type*} [MetricSpace X] {T : Set X} (hT : IsCompact T)
    (hT' : IsTotallyDisconnected T) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (m : ℕ) (C : Fin m → Set X) (ε : ℝ), 0 < ε ∧
      (∀ i, IsCompact (C i) ∧ (C i).Nonempty ∧ diam (C i) < ε₀ / 2) ∧ T = ⋃ i, C i ∧
      (∀ i j, i ≠ j → Disjoint (thickening ε (C i)) (thickening ε (C j))) ∧
      (∀ i, ∃ z ∈ C i, thickening ε (C i) ⊆ ball z ε₀) ∧
      thickening ε T = ⋃ i, thickening ε (C i) := by
  sorry

/-- **The widths cannot be strictly increasing.**  Let `n ≥ 1` and `w 1 > 0`.  If every width `w p` is a natural
multiple of one of finitely many positive areas, then the widths do not satisfy both `w p < w (p + 1)` for all
`p ≥ 1` and the Weyl bound `w p ≤ C p ^ (1 / (n + 1))`. -/
theorem not_strictly_increasing_widths {R n : ℕ} (hn : 1 ≤ n) {a : Fin R → ℝ} (ha : ∀ i, 0 < a i)
    {C : ℝ} {w : ℕ → ℝ} (hpos : 0 < w 1) (hmono : ∀ p, 1 ≤ p → w p < w (p + 1))
    (hval : ∀ p, 1 ≤ p → ∃ (i : Fin R) (m : ℕ), w p = m * a i)
    (hweyl : ∀ p : ℕ, 1 ≤ p → w p ≤ C * (p : ℝ) ^ (1 / ((n : ℝ) + 1))) : False := by
  sorry

end

section

open Set

open scoped ENNReal

/-- Let `P` be a submodular functional that depends only on `A ∩ B`.  Let `E` be a minimizer among
the sets that lie in `D` inside `B`, and let `D` be a minimizer among the larger sets with `P D` finite,
always for changes with compact support in `B`.  Then `E` is a minimizer among all sets. -/
theorem le_of_minimizing_below_barrier {X : Type*} [TopologicalSpace X] {B : Set X}
    {P : Set X → ℝ≥0∞} (hlocal : ∀ A C, A ∩ B = C ∩ B → P A = P C)
    (hsub : ∀ A C, P (A ∩ C) + P (A ∪ C) ≤ P A + P C) {E D : Set X} (hED : E ∩ B ⊆ D)
    (hD : P D ≠ ⊤)
    (hE : ∀ G, (∃ K ⊆ B, IsCompact K ∧ symmDiff G E ⊆ K) → G ∩ B ⊆ D → P E ≤ P G)
    (hDmin : ∀ H, (∃ K ⊆ B, IsCompact K ∧ symmDiff H D ⊆ K) → D ∩ B ⊆ H → P D ≤ P H)
    {G : Set X} (hG : ∃ K ⊆ B, IsCompact K ∧ symmDiff G E ⊆ K) : P E ≤ P G := by
  sorry

end

section

open Set MeasureTheory

/-- **The increases of mass add up.**  Let the mass of `Φ₀ - Φ v` be at most `m` for `v ∈ S`, and let `Δ v` be a
change that is supported in `U v` and raises the mass of `Φ v` by at most `d v`.  If the sets `U v` are
disjoint, then the simultaneous change of `Φ₀` by all `Δ v` raises its mass by at most the sum of the
numbers `d v + 2 m`. -/
theorem mass_add_sum_le {A P ι : Type*} [AddCommGroup A] [MeasurableSpace P]
    (mass : A → Measure P) [∀ a, IsFiniteMeasure (mass a)] (h0 : mass 0 = 0)
    (hneg : ∀ a, mass (-a) = mass a) (hadd : ∀ a b, mass (a + b) ≤ mass a + mass b) (S : Finset ι)
    {U : ι → Set P} (hU : ∀ v ∈ S, MeasurableSet (U v))
    (hdisj : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (U v) (U w)) {Φ₀ : A} {Φ Δ : ι → A} {d : ι → ℝ}
    {m : ℝ} (hsupp : ∀ v ∈ S, mass (Δ v) (U v)ᶜ = 0)
    (hclose : ∀ v ∈ S, (mass (Φ₀ - Φ v) univ).toReal ≤ m)
    (hchange : ∀ v ∈ S, (mass (Φ v + Δ v) univ).toReal ≤ (mass (Φ v) univ).toReal + d v) :
    (mass (Φ₀ + ∑ v ∈ S, Δ v) univ).toReal ≤
      (mass Φ₀ univ).toReal + ∑ v ∈ S, (d v + 2 * m) := by
  sorry

end

section

open Set MeasureTheory

variable {m : ℕ}

/-- Let `κ` be a probability measure under which all coordinates are at most `ε` in absolute value.  The mollified
minimum is monotone, it commutes with the addition of constants, and it does not depend on coordinates that
exceed another one by `2 ε`. -/
theorem mollMin_properties (κ : Measure (Fin (m + 1) → ℝ)) [IsProbabilityMeasure κ] {ε : ℝ}
    (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε) :
    Monotone (mollMin κ) ∧ (∀ z (t : ℝ), mollMin κ (fun i => z i + t) = mollMin κ z + t) ∧
      ∀ z z' : Fin (m + 1) → ℝ, ∀ j, z j = z' j →
        (∀ i, z i ≠ z' i → z j + 2 * ε ≤ z i ∧ z j + 2 * ε ≤ z' i) →
        mollMin κ z = mollMin κ z' := by
  sorry

/-- **The gradient of the mollified minimum**, where it exists, is a convex combination of the unit vectors of
the active coordinates: its entries are nonnegative, their sum is one, and the entry of a coordinate that
exceeds another one by more than `2 ε` is zero.  Here `κ` is a probability measure under which all coordinates
are at most `ε` in absolute value. -/
theorem mollMin_gradient (κ : Measure (Fin (m + 1) → ℝ)) [IsProbabilityMeasure κ] {ε : ℝ}
    (hε : ∀ᵐ y ∂κ, ∀ i, |y i| ≤ ε) {z : Fin (m + 1) → ℝ} {L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt (mollMin κ) L z) :
    (∀ i, 0 ≤ L (Pi.single i 1)) ∧ ∑ i, L (Pi.single i 1) = 1 ∧
      ∀ i j, z j + 2 * ε < z i → L (Pi.single i 1) = 0 := by
  sorry

end

section

open Set Filter Topology MeasureTheory

open scoped ENNReal

/-- **Cutoff functions near a small set.**  Let `1 ≤ q < n`.  Let `μ` be a measure with `μ (B_r(x)) ≤ C r ^ n` for
the balls of radius at most `r₀`, and let `K` be a compact set with vanishing Hausdorff measure of
dimension `n - q`.  Then for every `ε > 0` there is a Lipschitz function `φ` with values in `[0, 1]`
that vanishes near `K` and equals one outside a set of measure less than `ε`, and a function `G` that
bounds its local Lipschitz constants with `∫ G ^ q dμ < ε`. -/
theorem exists_cutoff_of_null {X : Type*} [Nonempty X] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) {n q : ℕ} (hq : 1 ≤ q) (hqn : q < n) {C r₀ : ℝ} (hC : 0 ≤ C)
    (hr₀ : 0 < r₀)
    (hμ : ∀ x r, 0 < r → r ≤ r₀ → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ n)) {K : Set X}
    (hK : IsCompact K) (hnull : μH[((n - q : ℕ) : ℝ)] K = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : X → ℝ) (G : X → ℝ≥0∞), (∃ L, LipschitzWith L φ) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, φ x = 0) ∧ μ {x | φ x ≠ 1} < ENNReal.ofReal ε ∧
      Measurable G ∧
      (∀ x, limsup (fun y => ENNReal.ofReal |φ y - φ x| / edist y x) (𝓝[≠] x) ≤ G x) ∧
      ∫⁻ x, G x ^ q ∂μ < ENNReal.ofReal ε := by
  sorry

end

section

open Set Filter Topology MeasureTheory

/-- **The exceptional set is countable.**  Let `H` be a measurable function on a space of finite
measure, for example the mean curvature of the boundary.  For all but countably many `c` the set where
`H` takes one of finitely many nonzero multiples of `c` has measure zero. -/
theorem countable_exceptional {X κ : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {H : X → ℝ} (hH : Measurable H) [Finite κ] {a : κ → ℝ} (ha : ∀ i, a i ≠ 0) :
    {c : ℝ | μ {x | ∃ i, H x = a i * c} ≠ 0}.Countable := by
  sorry

/-- **Admissible parameters decrease to zero.**  Let `μ` be a finite measure and `H` a measurable function.  Let `D`
be the set of the parameters in `(0, c₀)` outside the exceptional set
`{c | μ {H = ± c or H = - c / (8 m)} ≠ 0}`, `m > 0`, and let the volume function `v` be nonincreasing on `D`.
Then some sequence in `D` decreases strictly to zero, and at its members `v` is continuous along `D`. -/
theorem exists_admissible_sequence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {H : X → ℝ} (hH : Measurable H) {m c₀ : ℝ} (hm : 0 < m) (hc₀ : 0 < c₀)
    {D : Set ℝ} (hD : D = {c ∈ Ioo 0 c₀ | μ {x | H x = c ∨ H x = -c ∨ H x = -(c / (8 * m))} = 0})
    {v : ℝ → ℝ} (hv : AntitoneOn v D) :
    ∃ c : ℕ → ℝ, StrictAnti c ∧ Tendsto c atTop (𝓝 0) ∧
      ∀ k, c k ∈ D ∧ ContinuousWithinAt v D (c k) := by
  sorry

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **The trace estimate for the modified Riesz kernel.**  Let `n ≥ 1`, and let `r > 0` be a smooth function with
gradient of length one whose Hessian traces over hyperplanes are at least `(n - |∇^T r|²) / r - C r`,
as for the distance to a point.  Let `K' = - w` with `w(t) = exp (l t) / t ^ (n - 1)`.  If `l r ≤ n`,
then for every hyperplane, given by its unit normal `ν`, and every `A₀`,
`tr ∇² (K ∘ r) + A₀ |∇ (K ∘ r)| ≤ (- l + A₀ + C r) w(r)`. -/
theorem hypTrace_rieszKernel_le (hn : 1 ≤ n) {e : Fin (n + 1) → Field n M} {V : Set M}
    (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y)
    (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y) {r : M → ℝ}
    (hr : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ r y) (hr0 : ∀ y ∈ V, 0 < r y)
    (hr1 : ∀ y ∈ V, ‖gradField e r y‖ = 1) {l C A₀ : ℝ} {K : ℝ → ℝ}
    (hK : ∀ t, 0 < t → HasDerivAt K (-(Real.exp (l * t) / t ^ (n - 1))) t) {y : M} (hy : y ∈ V)
    (hl : l * r y ≤ n) {ν : Fin (n + 1) → ℝ} (hν : ∑ i, ν i ^ 2 = 1)
    (hhess : ((n : ℝ) - hypSq ν fun i => mvfderiv (𝓡∂ (n + 1)) r y (e i y)) / r y - C * r y ≤
      hypTrace ν fun i j => hess e r y (e i y) (e j y)) :
    hypTrace ν (fun i j => hess e (fun z => K (r z)) y (e i y) (e j y))
        + A₀ * ‖gradField e (fun z => K (r z)) y‖ ≤
      (-l + A₀ + C * r y) * (Real.exp (l * r y) / r y ^ (n - 1)) := by
  sorry

end

section

/-- The choice on a finite set of vertices of the cubical grid of dimension `m`, with at least `5 ^ m`
bounded sets at every vertex.  If the family at every vertex is spread (`IsSpread`), then one can choose one
set at each vertex such that vertices at distance at most two get disjoint sets. -/
theorem exists_disjoint_selection_grid {P : Type*} [MetricSpace P] {m : ℕ}
    (V : Finset (Fin m → ℤ)) (F : (Fin m → ℤ) → Finset (Set P))
    (hbd : ∀ v ∈ V, ∀ U ∈ F v, Bornology.IsBounded U) (hspread : ∀ v ∈ V, IsSpread (F v))
    (hcard : ∀ v ∈ V, 5 ^ m ≤ (F v).card) :
    ∃ U : (Fin m → ℤ) → Set P, (∀ v ∈ V, U v ∈ F v) ∧
      ∀ v ∈ V, ∀ w ∈ V, v ≠ w → (∀ i, |v i - w i| ≤ 2) → Disjoint (U v) (U w) := by
  sorry

end

section

open Filter Topology Asymptotics Matrix

/-- **No contact of sheets with mean curvatures `c` and `- c`.**  Near `y₀`, in a set `H` that is the whole space
or a coordinate half space with `y₀` on its boundary, let `u₁ ≤ u₂` have second order expansions at `y₀` with the
same value and the same first order part `ℓ`.  If the symmetric matrices `B₁` and `B₂` of second derivatives
satisfy `tr (a B₁) + β = c` and `tr (a B₂) + β = - c` with a positive semidefinite matrix `a`, then `c ≤ 0`. -/
theorem not_contact_of_opposite_signs {n : ℕ} {H : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hH : H = Set.univ ∨ ∃ i, y₀ i = 0 ∧ H = {y | 0 ≤ y i})
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {B₁ B₂ a : Matrix (Fin n) (Fin n) ℝ} {v β c : ℝ} (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (h₁ : (fun y => u₁ y - v - ℓ (y - y₀) - (∑ i, ∑ j, (y - y₀) i * B₁ i j * (y - y₀) j) / 2)
      =o[𝓝[H] y₀] fun y => ‖y - y₀‖ ^ 2)
    (h₂ : (fun y => u₂ y - v - ℓ (y - y₀) - (∑ i, ∑ j, (y - y₀) i * B₂ i j * (y - y₀) j) / 2)
      =o[𝓝[H] y₀] fun y => ‖y - y₀‖ ^ 2)
    (hle : ∀ᶠ y in 𝓝[H] y₀, u₁ y ≤ u₂ y) (ha : a.PosSemidef) (he₁ : (a * B₁).trace + β = c)
    (he₂ : (a * B₂).trace + β = -c) : c ≤ 0 := by
  sorry

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **The regularized minimum is a supersolution.**  Let `w₁` and `w₂` be smooth solutions of `Δ w + q w = 0`
with a potential `q ≥ 0`.  For `δ > 0` their regularized minimum satisfies `Δ w + q w ≤ 0`, and its derivative
vanishes in every direction in which the derivatives of `w₁` and `w₂` vanish. -/
theorem laplacian_smoothMin_le {e : Fin (n + 1) → Field n M} {V : Set M} (hV : IsOpen V)
    (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y)
    {q w₁ w₂ : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hq : ∀ y ∈ V, 0 ≤ q y)
    (hw₁ : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w₁ y)
    (hw₂ : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ w₂ y)
    (h₁ : ∀ y ∈ V, laplacian e w₁ y + q y * w₁ y = 0)
    (h₂ : ∀ y ∈ V, laplacian e w₂ y + q y * w₂ y = 0) {y : M} (hy : y ∈ V) :
    laplacian e (fun z => smoothMin δ (w₁ z) (w₂ z)) y + q y * smoothMin δ (w₁ y) (w₂ y) ≤ 0 ∧
      ∀ v, mvfderiv (𝓡∂ (n + 1)) w₁ y v = 0 → mvfderiv (𝓡∂ (n + 1)) w₂ y v = 0 →
        mvfderiv (𝓡∂ (n + 1)) (fun z => smoothMin δ (w₁ z) (w₂ z)) y v = 0 := by
  sorry

end

section

open Set MeasureTheory

/-- **The projection error.**  For unit vectors `e` and `ν` the numbers `⟨A e, e⟩` and `⟨A ν, ν⟩` differ by at most `2 z ‖A‖`, where
`z ^ 2 = 1 - ⟨e, ν⟩ ^ 2`.  In finite dimension this is the difference of the traces of `A` over the hyperplanes orthogonal to `e` and `ν`. -/
theorem abs_inner_sub_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) {e ν : E} (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) :
    |inner ℝ (A e) e - inner ℝ (A ν) ν| ≤ 2 * √(1 - inner ℝ e ν ^ 2) * ‖A‖ := by
  sorry

/-- **The tilt estimate.**  Let `0 ≤ z ≤ 1`, `L ≥ 2 r + 2`, and let `M` be the total mass.  The test field
`F(s) ∂_s` with `F' = 1` for `0 < s < r` and `F' = - r / (L - 1 - r)` for `r < s < L - 1` gives the first
variation `∫ (F' z² + R) = 0`, which is a hypothesis here, with `|R| ≤ a r + η`.  Then `∫ z²` over
`0 < s < r` is at most `M (2 r / L + a r + η)`. -/
theorem tilt_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s z R : X → ℝ}
    (hs : Measurable s) (hz : Measurable z) (hR : Measurable R) (hz0 : ∀ x, 0 ≤ z x)
    (hz1 : ∀ x, z x ≤ 1) {r L a η : ℝ} (hr : 0 < r) (hL : r + 1 + L / 2 ≤ L) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (hRle : ∀ x, 0 < s x → s x < L - 1 → |R x| ≤ a * r + η)
    (hfirst : ∫ x in {x | 0 < s x ∧ s x < L - 1},
      ((if s x < r then 1 else -(r / (L - 1 - r))) * z x ^ 2 + R x) ∂μ = 0) :
    ∫ x in {x | 0 < s x ∧ s x < r}, z x ^ 2 ∂μ ≤ (μ univ).toReal * (2 * r / L + a * r + η) := by
  sorry

/-- **The total projection error.**  Let `0 < r ≤ 1` and `0 ≤ z ≤ 1`, let `M` be the total mass, and suppose
the tilt estimate `∫ z² ≤ M (2 r / L + n κ r + η)` over the initial interval, with `L = r ^ (-5 / 4)` and
`κ = r ^ (3 / 2)`.  Then the integral of `z / r` over the initial interval is at most
`M (√(2 + n) r ^ (1 / 8) + √η / r)`. -/
theorem projection_error_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s z : X → ℝ} (hs : Measurable s) (hz : Measurable z) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1)
    {r L κ η : ℝ} {n : ℕ} (hr : 0 < r) (hr1 : r ≤ 1) (hL : L = r ^ (-(5 / 4) : ℝ))
    (hκ : κ = r ^ (3 / 2 : ℝ)) (hη : 0 ≤ η)
    (h : ∫ x in {x | 0 < s x ∧ s x < r}, z x ^ 2 ∂μ ≤
      (μ univ).toReal * (2 * r / L + n * κ * r + η)) :
    r⁻¹ * ∫ x in {x | 0 < s x ∧ s x < r}, z x ∂μ ≤
      (μ univ).toReal * (√(2 + n) * r ^ (1 / 8 : ℝ) + √η / r) := by
  sorry

end

section

open Set Filter Topology Bundle Manifold Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **The vertical divergence identity.**  Let `U` be a smooth field of length one near `x`, for
example `∂_s`, let `s` be a smooth function with `ds(U) = 1` at `x`, and let `F` be smooth at `s(x)`.  Let `T` be
the hyperplane with unit normal `√(1 - z²) U + z v`, where `v` is a unit vector orthogonal to `U`.  Then
`div_T (F(s) U) = F div U + (F' - F ⟨∇_v U, v⟩) z² - F' z √(1 - z²) ds(v)
  - F z √(1 - z²) ⟨∇_U U, v⟩`. -/
theorem divAlong_vertical {U : Field n M} {s : M → ℝ} {F : ℝ → ℝ} {x : M}
    (hU : FieldSmoothAt ∞ U x) (hU1 : ∀ᶠ y in 𝓝 x, ‖U y‖ = 1)
    (hs : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ s x) (hF : ContDiffAt ℝ ∞ F (s x))
    (hsU : mvfderiv (𝓡∂ (n + 1)) s x (U x) = 1) {T : Submodule ℝ (TangentSpace (𝓡∂ (n + 1)) x)}
    (hT : finrank ℝ T = n) {v : TangentSpace (𝓡∂ (n + 1)) x} (hv : ‖v‖ = 1)
    (hvU : inner ℝ (U x) v = 0) {z : ℝ} (hz : z ^ 2 ≤ 1)
    (hν : ∀ w ∈ T, inner ℝ (√(1 - z ^ 2) • U x + z • v) w = 0) :
    divAlong (fun y => F (s y) • U y) x T =
      F (s x) * divAlong U x ⊤ + (deriv F (s x) - F (s x) * inner ℝ (nabla U x v) v) * z ^ 2
        - deriv F (s x) * (z * √(1 - z ^ 2)) * mvfderiv (𝓡∂ (n + 1)) s x v
        - F (s x) * (z * √(1 - z ^ 2)) * inner ℝ (nabla U x (U x)) v := by
  sorry

end

section

open Set

/-- **The collar map.**  If `τ₁`, `τ₂` have values in `[0, η / 2]` and Lipschitz constants at most
`η / 2`, `0 < η ≤ 1 / 100`, and `φ` is `1` for `s ≤ 0`, `0` for `s ≥ 1`, with values in `[0, 1]` and
Lipschitz constant `2`, then with `w = √η` the map takes the region above the graph of `τ₁`
bijectively to the region above the graph of `τ₂` and the first graph to the second.  It is the
identity above the collar, moves points by at most `η`, and changes the difference of the heights of two points
by at most `5 √η` times the sum of their distance in `X` and the difference of their heights. -/
theorem collarMap_spec {X : Type*} [PseudoMetricSpace X] {τ₁ τ₂ : X → ℝ} {φ : ℝ → ℝ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 100) (h₁ : ∀ x, τ₁ x ∈ Icc 0 (η / 2)) (h₂ : ∀ x, τ₂ x ∈ Icc 0 (η / 2))
    (hL₁ : ∀ x y, |τ₁ x - τ₁ y| ≤ η / 2 * dist x y) (hL₂ : ∀ x y, |τ₂ x - τ₂ y| ≤ η / 2 * dist x y)
    (hφ1 : ∀ s ≤ 0, φ s = 1) (hφ0 : ∀ s, 1 ≤ s → φ s = 0) (hφ : ∀ s, φ s ∈ Icc 0 1)
    (hφL : ∀ s t, |φ s - φ t| ≤ 2 * |s - t|) :
    BijOn (collarMap τ₁ τ₂ φ √η) {q | τ₁ q.1 ≤ q.2} {q | τ₂ q.1 ≤ q.2} ∧
    (∀ x, collarMap τ₁ τ₂ φ √η (x, τ₁ x) = (x, τ₂ x)) ∧
    (∀ q : X × ℝ, τ₁ q.1 + √η ≤ q.2 → collarMap τ₁ τ₂ φ √η q = q) ∧
    (∀ q : X × ℝ, |(collarMap τ₁ τ₂ φ √η q).2 - q.2| ≤ η) ∧
    ∀ p q : X × ℝ, |((collarMap τ₁ τ₂ φ √η p).2 - (collarMap τ₁ τ₂ φ √η q).2) - (p.2 - q.2)| ≤
      5 * √η * (dist p.1 q.1 + |p.2 - q.2|) := by
  sorry

end

section

open MeasureTheory Filter Topology

/-- **Stability on the normal double cover.**  `Q` is the stability form on the double cover, `T` the
action of the deck involution on functions, and `N φ = |φ|`.  What is used: `Q` is symmetric and invariant
under `T`, `Q (N φ, N φ) = Q (φ, φ)`, and `N φ` is invariant if `T φ = - φ`.  If the form is nonnegative on
invariant functions, then it is nonnegative. -/
theorem nonneg_of_nonneg_on_invariant {F : Type*} [AddCommGroup F] [Module ℝ F]
    (Q : LinearMap.BilinForm ℝ F) (hsymm : ∀ u v, Q u v = Q v u) (T : F →ₗ[ℝ] F) (hT : ∀ u, T (T u) = u)
    (hQT : ∀ u v, Q (T u) (T v) = Q u v) (N : F → F) (hN : ∀ u, Q (N u) (N u) = Q u u)
    (hNT : ∀ u, T u = -u → T (N u) = N u) (hinv : ∀ u, T u = u → 0 ≤ Q u u) (u : F) : 0 ≤ Q u u := by
  sorry

/-- **Stability of the cross-section.**  If the second variation of `ℝ ^ d × Σ₀` is nonnegative on the
functions `ψ (y / R) φ (w)` for all `R > 0`, where `∫ ψ² > 0`, then the second variation of `Σ₀` is nonnegative
on `φ`.  Here `G` is the squared length of the gradient of `φ`, `H` that of `ψ`, and `q` the potential, and the
integrals of these terms converge. -/
theorem nonneg_of_product {d : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    {φ G q : S → ℝ} (hφ : Integrable (fun w => φ w ^ 2) μ) (hG : Integrable G μ)
    (hq : Integrable (fun w => q w * φ w ^ 2) μ) {ψ H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Integrable fun y => ψ y ^ 2) (hψ0 : 0 < ∫ y, ψ y ^ 2) (hH : Integrable H)
    (hstable : ∀ R : ℝ, 0 < R → 0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × S,
      (R⁻¹ ^ 2 * H (R⁻¹ • p.1) * φ p.2 ^ 2 + ψ (R⁻¹ • p.1) ^ 2 * G p.2 -
        q p.2 * (ψ (R⁻¹ • p.1) * φ p.2) ^ 2) ∂(volume.prod μ)) :
    0 ≤ ∫ w, (G w - q w * φ w ^ 2) ∂μ := by
  sorry

end

section

open Set Filter Topology

variable {X : Type*}

/-- **The cup product step.**  Let the compact metric space of parameters be the union of the invariant sets `A` and
`O`, `A` closed and `O` open.  If `λ ^ p` vanishes on `A`, `p ≥ 1`, and the double cover is trivial over `O`,
then `λ ^ (p + 1)` vanishes on the whole space. -/
theorem cupPowerVanishes_of_union [MetricSpace X] [CompactSpace X] {τ : X → X} (hτc : Continuous τ)
    (hτ : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {q : ℕ} {A O : Set X} (hA : IsClosed A)
    (hAτ : ∀ x ∈ A, τ x ∈ A) (hO : IsOpen O) (hOτ : ∀ x ∈ O, τ x ∈ O) (hcover : ∀ x, x ∈ A ∨ x ∈ O)
    {l : X → ZMod 2} (hl : ∀ x ∈ O, l (τ x) = l x + 1) (hlc : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, l y = l x)
    (hvan : CupPowerVanishes (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) (q + 1)) :
    CupPowerVanishes τ (q + 2) := by
  sorry

/-- **The class of a double cover with connected total space is not zero.**  So the condition `detects` of
`IsSweepout` can hold for `p = 1`, for example for the double cover of the circle by itself, which is not
constructed here. -/
theorem not_cupPowerVanishes_one [TopologicalSpace X] [ConnectedSpace X] (τ : X → X) :
    ¬ CupPowerVanishes τ 1 := by
  sorry

end

section

open Set Metric

/-- **Iteration of the covering step.**  Let `E r` be subsets of the compact set `K` that increase with `r`.
Suppose that for all `0 < R ≤ R₀` and `x ∈ K` finitely many balls with centers in `K` and radii `θ y R` cover
`E R ∩ B_R(x)`, where `b ≤ θ y ≤ 1 / 4` and `∑ θ y ^ d ≤ 1 / 2`, with `b, d > 0`.  Then for `0 < r ≤ R₀` at
most `C r ^ (-d)` balls of radius `r` with centers in `K` cover `E r`. -/
theorem exists_cover_of_decay {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {E : ℝ → Set X} (hE : ∀ r, E r ⊆ K) (hmono : ∀ r R, 0 < r → r ≤ R → E r ⊆ E R)
    {d b R₀ : ℝ} (hd : 0 < d) (hb : 0 < b) (hR₀ : 0 < R₀)
    (hdecay : ∀ R ∈ Ioc 0 R₀, ∀ x ∈ K, ∃ (t : Finset X) (θ : X → ℝ), (∀ y ∈ t, y ∈ K) ∧
      (∀ y ∈ t, b ≤ θ y ∧ θ y ≤ 1 / 4) ∧ E R ∩ ball x R ⊆ ⋃ y ∈ t, ball y (θ y * R) ∧
      ∑ y ∈ t, θ y ^ d ≤ 1 / 2) :
    ∃ C : ℝ, ∀ r ∈ Ioc 0 R₀, ∃ t : Finset X, (∀ y ∈ t, y ∈ K) ∧ (t.card : ℝ) ≤ C * r ^ (-d) ∧
      E r ⊆ ⋃ y ∈ t, ball y r := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

/-- **The lower estimate of Proposition 5.2**, from the regions.  In the paper `A` is the largest area `A_c` of a
component of `reg Γ_c` and `b p` is the limiting product width `b_p(c)`.  Here they are numbers with `b 0 = 0`
such that the regions `HasRegions` exist for every `p` and every error `δ > 0`. -/
theorem lower_estimate {n : ℕ} {A : ℝ} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (h : ∀ p, ∀ δ > 0, HasRegions n p (b p - δ) (A - δ) (b (p + 1) + δ)) (p : ℕ) :
    A ≤ b (p + 1) - b p := by
  sorry

end

section

open Set MeasureTheory

/-- **Boundary monotonicity.**  Let `K, A ≥ 0`, let `P ≥ 0` be nondecreasing on `(0, r₀)` and suppose the inequality
`(n - K s) P ≤ s (1 + K s) P' + A s (1 + K s) P` almost everywhere, which the Fermi radial field gives.  Then
`exp (((n + 1) K + A) s) P(s) / s ^ n` is nondecreasing. -/
theorem monotoneOn_of_fermi_inequality {n : ℕ} {r₀ K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) {P : ℝ → ℝ}
    (hmono : MonotoneOn P (Ioo 0 r₀)) (hnonneg : ∀ r ∈ Ioo 0 r₀, 0 ≤ P r)
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 r₀)),
      ((n : ℝ) - K * s) * P s ≤ s * (1 + K * s) * deriv P s + A * s * (1 + K * s) * P s) :
    MonotoneOn (fun s => Real.exp ((((n : ℝ) + 1) * K + A) * s) * (P s / s ^ n)) (Ioo 0 r₀) := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold

open scoped ContDiff ENNReal

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

variable [MeasurableSpace M] [BorelSpace M]

variable [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)]

/-- **The perimeter is superadditive** in the region: for disjoint `U, V ⊆ W` the perimeters of `E` in `U` and in `V` add up to at most the
perimeter of `E` in `W`.  The volume is finite on compact sets here, as it is for
the Riemannian distance (`isFiniteMeasureOnCompacts_volume`). -/
theorem perimeter_add_le {E U V W : Set M} (hd : Disjoint U V) (hU : U ⊆ W) (hV : V ⊆ W) :
    perimeter n E U + perimeter n E V ≤ perimeter n E W := by
  sorry

/-- **Lower semicontinuity**: along a family that is continuous in volume, the members with perimeter at
most `w` form a closed set.  The volume is finite on compact sets. -/
theorem isClosed_perimeter_le {Y : Type*} [TopologicalSpace Y] {U : Set M} (hU : MeasurableSet U)
    {E : Y → Set M} (hE : ∀ y, MeasurableSet (E y))
    (hcont : ∀ y₀, Tendsto (fun y => (μHE[n + 1] : Measure M) (symmDiff (E y) (E y₀) ∩ U)) (𝓝 y₀) (𝓝 0))
    (w : ℝ≥0∞) : IsClosed {y | perimeter n (E y) U ≤ w} := by
  sorry

end

section

open Set Polynomial

/-- **The area of all slices.**  If the piece `i` has area `a i ≤ A` and its heights are shifted into
the interval `J i`, and the `J i` are pairwise disjoint, then the slices at the roots of a nonzero
polynomial of degree at most `p` have total area at most `p A`. -/
theorem sum_slices_le {ι : Type*} (s : Finset ι) {J : ι → Set ℝ}
    (hJ : (s : Set ι).PairwiseDisjoint J) {a : ι → ℝ} {A : ℝ} (ha : ∀ i ∈ s, a i ≤ A) (hA : 0 ≤ A)
    {P : ℝ[X]} (hP : P ≠ 0) {p : ℕ} (hdeg : P.natDegree ≤ p) :
    ∑ i ∈ s, ({x | P.IsRoot x ∧ x ∈ J i}.ncard : ℝ) * a i ≤ p * A := by
  sorry

end

section

open Set MeasureTheory Metric Filter

open scoped Topology

/-- **The height near a touching point.**  A nonnegative function that vanishes at `z₀`, with a
derivative that is Hölder continuous with exponent one half at `z₀`, is at most
`(2 / 3) L |y - z₀| ^ (3 / 2)`. -/
theorem height_le_of_touching {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ}
    {u' : E → E →L[ℝ] ℝ} {z₀ : E} {r L : ℝ} (hu : ∀ y ∈ ball z₀ r, HasFDerivAt u (u' y) y)
    (hL : ∀ y ∈ ball z₀ r, ‖u' y - u' z₀‖ ≤ L * ‖y - z₀‖ ^ (1 / 2 : ℝ)) (h0 : u z₀ = 0)
    (hnonneg : ∀ y ∈ ball z₀ r, 0 ≤ u y) {y : E} (hy : y ∈ ball z₀ r) :
    u y ≤ 2 / 3 * L * ‖y - z₀‖ ^ (3 / 2 : ℝ) := by
  sorry

/-- **The radius of the wedge.**  Let `n ≥ 1`.  Let `G` be the set where the height is positive and let `φ s` be the
volume of `G ∩ B_s(y₀)`.  In the paper `- (c₁ - C₁ m r₀ ^ (3 / 2)) φ(s) + C₁ r₀ ^ (3 / 2) φ'(s)` bounds the
change of the functional under the deletion of the wedge over `B_s(y₀)`.  If `r₀` is small and
`B_{r₀}(y₀) ⊆ G`, then this expression is negative for some `s` between `r₀` and `2 r₀`. -/
theorem exists_wedge_radius {n : ℕ} (hn : 1 ≤ n) {c₁ C₁ m : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ r₀, 0 < r₀ → r₀ < r → ∀ (G : Set (EuclideanSpace ℝ (Fin n))) (y₀ : _),
      MeasurableSet G → ball y₀ r₀ ⊆ G → ∃ s ∈ Ioo r₀ (2 * r₀),
        DifferentiableAt ℝ (fun s => (volume (G ∩ ball y₀ s)).toReal) s ∧
        -(c₁ - C₁ * m * r₀ ^ (3 / 2 : ℝ)) * (volume (G ∩ ball y₀ s)).toReal +
          C₁ * r₀ ^ (3 / 2 : ℝ) * deriv (fun s => (volume (G ∩ ball y₀ s)).toReal) s < 0 := by
  sorry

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

variable {n}

/-- **The first width**: `J(V) ≤ ω_1(U)` for open sets `V ⊆ U` with `V` of finite volume, and also
`J(V) ≤ ω_{p + 1}(U)`.  The volume is finite on compact sets. -/
theorem halfPerimeter_le_width [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)] {U V : Set M}
    (_hU : IsOpen U) (_hV : IsOpen V) (hVU : V ⊆ U)
    (hfin : (μHE[n + 1] : Measure M) V ≠ ⊤) (p : ℕ) : halfPerimeter n V ≤ width n (p + 1) U := by
  sorry

variable [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)]

omit [IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M)] in
/-- **The Lusternik-Schnirelmann inequality** in the proof of Proposition 5.2, `p ≥ 1`: let `U₁` and `U₂` be
disjoint open subsets of the open set `U`, and let `U₂` have finite volume.  Then the widths satisfy
`ω_p(U₁) + J(U₂) ≤ ω_{p + 1}(U)`. -/
theorem width_add_halfPerimeter_le [IsRiemannianManifold (𝓡∂ (n + 1)) M] {p : ℕ} (hp : 1 ≤ p) {U U₁ U₂ : Set M} (hU : IsOpen U) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (h₁ : U₁ ⊆ U) (h₂ : U₂ ⊆ U) (hd : Disjoint U₁ U₂)
    (hfin : (μHE[n + 1] : Measure M) U₂ ≠ ⊤) :
    width n p U₁ + halfPerimeter n U₂ ≤ width n (p + 1) U := by
  sorry

end

section

open Set MeasureTheory Filter

open scoped Topology ENNReal

/-- **The minimizer vanishes near a pinched point.**  Let the volume `v` be nonnegative and nondecreasing with
the isoperimetric inequality `a v ^ (n / (n + 1)) ≤ b v' + c v` almost everywhere, `a, b > 0`, `c ≥ 0`.  If
moreover `v s ≤ C s ^ (n + 2)`, because the pinched side lies below a graph of quadratic height, then `v`
vanishes for some positive radius. -/
theorem volume_eq_zero_of_pinched {n : ℕ} {s₀ a b c C : ℝ} (hs₀ : 0 < s₀) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) {v : ℝ → ℝ} (hmono : MonotoneOn v (Ioc 0 s₀)) (hnonneg : ∀ s ∈ Ioc 0 s₀, 0 ≤ v s)
    (hiso : ∀ᵐ s ∂(volume.restrict (Ioo 0 s₀)),
      a * v s ^ ((n : ℝ) / (n + 1)) ≤ b * deriv v s + c * v s)
    (hpinch : ∀ s ∈ Ioc 0 s₀, v s ≤ C * s ^ (n + 2)) : ∃ s ∈ Ioc 0 s₀, v s = 0 := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric

open scoped ContDiff ENNReal

section Label

variable {Y : Type*} [MetricSpace Y]

end Label

variable (n : ℕ) {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [MeasurableSpace M] [BorelSpace M]

variable {n}

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- **A sweepout survives away from a compact totally disconnected set of phases.**  Let `U` have finite positive
volume, and let `T` be a compact totally disconnected set of phases that contains `1 - f` with `f`.  There is
`ε > 0`, which depends only on `T`, such that every `(p + 1)`-sweepout, `p ≥ 1`, with a compact parameter space
is a `p`-sweepout over a closed invariant set of parameters where the phases have distance at least `ε`
from `T`. -/
theorem exists_sweepout_away {U : Set M} (hUm : MeasurableSet U) (hU : (μHE[n + 1] : Measure M) U ≠ ⊤)
    (hU0 : (μHE[n + 1] : Measure M) U ≠ 0) {T : Set (Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U))}
    (hT : IsCompact T) (hT' : IsTotallyDisconnected T)
    (hTph : ∀ f ∈ T, ∃ E, MeasurableSet E ∧ f = phase n U E)
    (hTc : ∀ f ∈ T, phase n U univ - f ∈ T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X)
      (E : X → Set M), IsSweepout n (q + 2) U τ E →
      ∃ (A : Set X) (hAτ : ∀ x ∈ A, τ x ∈ A), IsClosed A ∧
        (∀ x ∈ A, phase n U (E x) ∉ thickening ε T) ∧
        IsSweepout n (q + 1) U (fun x : A => (⟨τ x, hAτ x x.2⟩ : A)) (fun x : A => E x) := by
  sorry

/-- **Consecutive widths are different.**  Let `U` have finite positive volume and `ω_p(U) < ∞`, `p ≥ 1`.  Let `T`
be a compact totally disconnected set of phases that contains `1 - f` with `f`.  Suppose that every
`p`-sweepout with all perimeters at most `ω_p(U) + δ`, `δ` small, has a member close to `T`.  Then
`ω_p(U) < ω_{p + 1}(U)`. -/
theorem width_lt_width_succ {U : Set M} (hUm : MeasurableSet U)
    (hU : (μHE[n + 1] : Measure M) U ≠ ⊤) (hU0 : (μHE[n + 1] : Measure M) U ≠ 0)
    {T : Set (Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U))}
    (hT : IsCompact T) (hT' : IsTotallyDisconnected T)
    (hTph : ∀ f ∈ T, ∃ E, MeasurableSet E ∧ f = phase n U E)
    (hTc : ∀ f ∈ T, phase n U univ - f ∈ T) {p : ℕ} (hp : 1 ≤ p) (hfin : width n p U ≠ ⊤)
    (hminmax : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X) (E : X → Set M),
        IsSweepout n p U τ E → (∀ x, perimeter n (E x) U ≤ width n p U + δ) →
        ∃ x, phase n U (E x) ∈ thickening ε T) :
    width n p U < width n (p + 1) U := by
  sorry

/-- **Exclusion of the uncut case** in the proof of Proposition 2.9.  Let `n ≥ 1`, and let `U` have finite positive volume.
Suppose that all widths of `U` are positive integer multiples of finitely many positive numbers, the areas of
the walls, that they satisfy the Weyl bound, and that for every `p` almost minimal sweepouts come close to a
compact totally disconnected set of phases that contains `1 - f` with `f`.  This is impossible. -/
theorem uncut_case_impossible {U : Set M} (hn : 1 ≤ n) (hUm : MeasurableSet U)
    (hU : (μHE[n + 1] : Measure M) U ≠ ⊤) (hU0 : (μHE[n + 1] : Measure M) U ≠ 0) {R : ℕ}
    {area : Fin R → ℝ} (harea : ∀ i, 0 < area i)
    (hval : ∀ p, 1 ≤ p → ∃ (i : Fin R) (m : ℕ), 0 < m ∧ width n p U = ENNReal.ofReal (m * area i))
    {C : ℝ} (hweyl : ∀ p : ℕ, 1 ≤ p → width n p U ≤ ENNReal.ofReal (C * (p : ℝ) ^ (1 / ((n : ℝ) + 1))))
    (hminmax : ∀ p, 1 ≤ p → ∃ T : Set (Lp ℝ 1 ((μHE[n + 1] : Measure M).restrict U)),
      IsCompact T ∧ IsTotallyDisconnected T ∧ (∀ f ∈ T, ∃ E, MeasurableSet E ∧ f = phase n U E) ∧
      (∀ f ∈ T, phase n U univ - f ∈ T) ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (τ : X → X) (E : X → Set M),
          IsSweepout n p U τ E → (∀ x, perimeter n (E x) U ≤ width n p U + δ) →
          ∃ x, phase n U (E x) ∈ thickening ε T) : False := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric

open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the preferred chart at `x` is Lipschitz near the image of `x`. -/
theorem exists_lipschitzOnWith_extChartAt_symm (x : M) :
    ∃ (C : ℝ≥0) (r : ℝ), 0 < r ∧
      ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ range (𝓡∂ (n + 1)) ⊆ (extChartAt (𝓡∂ (n + 1)) x).target ∧
      LipschitzOnWith C (extChartAt (𝓡∂ (n + 1)) x).symm
        (ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ range (𝓡∂ (n + 1))) := by
  sorry

variable [MeasurableSpace M] [BorelSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- **The volume is finite on compact sets.** -/
theorem isFiniteMeasureOnCompacts_volume :
    IsFiniteMeasureOnCompacts (μHE[n + 1] : Measure M) := by
  sorry

end

section

open Set Metric

open scoped ENNReal

/-- **Upper semicontinuity on compact sets.**  For `s > 0` the content of dimension `s` of a small neighborhood of
a compact set is at most a little larger than the content of the set. -/
theorem exists_content_thickening_le {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs : 0 < s)
    {K : Set X} (hK : IsCompact K) (hfin : hausdorffContent s K ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ hausdorffContent s (thickening δ K) ≤ hausdorffContent s K + ε := by
  sorry

/-- **Quantitative linear independence.**  If `s > j` and `c₀ > 0`, then a subset of the unit ball with content at
least `c₀` contains `j + 1` vectors such that each of them has at least the distance `ρ > 0` from the span
of the earlier ones, where `ρ` depends only on the dimension, on `s`, `j` and `c₀`. -/
theorem exists_independent_vectors {d j : ℕ} {s : ℝ} (hs : (j : ℝ) < s) {c₀ : ℝ≥0∞} (hc₀ : 0 < c₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : Set (EuclideanSpace ℝ (Fin d)), K ⊆ closedBall 0 1 →
      c₀ ≤ hausdorffContent s K → ∃ v : Fin (j + 1) → EuclideanSpace ℝ (Fin d), (∀ i, v i ∈ K) ∧
        ∀ i, ρ ≤ infDist (v i) (Submodule.span ℝ (v '' {k | k < i}) : Set _) := by
  sorry

end

section

open MeasureTheory Filter Topology

set_option maxHeartbeats 1000000 in
/-- **Absorption.**  Suppose the first variation identity for the fields `χ² exp(-l v) Z`, `l > 0`, with the
bounds below for its terms, and `v > 0` almost everywhere.  Then `l² ∫ χ² z² exp(-l v) → 0` as `l → ∞`. -/
theorem tendsto_sq_mul_integral {Ω : Type*} [MeasurableSpace Ω] {I : Measure Ω} [IsFiniteMeasure I]
    {v z χ a d c : Ω → ℝ} {C₀ C₁ G A V : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G)
    (hv : Measurable v) (hz : Measurable z) (hχ : Measurable χ) (ha : Measurable a)
    (hd : Measurable d) (hc : Measurable c) (hv0 : ∀ x, 0 ≤ v x) (hvV : ∀ x, v x ≤ V)
    (hvpos : ∀ᵐ x ∂I, 0 < v x) (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ1 : ∀ x, χ x ≤ 1) (haA : ∀ x, |a x| ≤ A)
    (hlow : ∀ x, 3 / 4 * z x ^ 2 - C₀ ^ 2 * v x ^ 2 ≤ a x) (hdiv : ∀ x, |d x| ≤ C₁ * (v x + z x))
    (hgrad : ∀ x, |c x| ≤ G * z x)
    (hvar : ∀ l : ℝ, 0 < l → l * ∫ x, χ x ^ 2 * Real.exp (-(l * v x)) * a x ∂I =
      ∫ x, Real.exp (-(l * v x)) * (χ x ^ 2 * d x + 2 * χ x * c x) ∂I) :
    Tendsto (fun l : ℝ => l ^ 2 * ∫ x, χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)) ∂I) atTop (𝓝 0) := by
  sorry

set_option maxHeartbeats 1000000 in
/-- **The first variation passes to the limit.**  Let `v > 0` almost everywhere and `l² ∫ χ² z² exp(-l v) → 0` as
`l → ∞`, as `tendsto_sq_mul_integral` gives.  Let `y = div_T Y` and `m = ⟨proj ∇v, Y⟩` for a field `Y` with
support in `{χ = 1}`, with `|m| ≤ L (z + C₀ v)`.  If the first variation vanishes on the fields
`(1 - exp(-l v)) Y`, `l > 0`, then it vanishes on `Y`. -/
theorem integral_eq_zero_of_weight {Ω : Type*} [MeasurableSpace Ω] {I : Measure Ω}
    [IsFiniteMeasure I] {v z χ y m : Ω → ℝ} {C₀ L D V : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hv : Measurable v) (hz : Measurable z) (hχ : Measurable χ) (hy : Measurable y)
    (hm : Measurable m) (hv0 : ∀ x, 0 ≤ v x) (hvV : ∀ x, v x ≤ V) (hvpos : ∀ᵐ x ∂I, 0 < v x)
    (hz0 : ∀ x, 0 ≤ z x) (hz1 : ∀ x, z x ≤ 1) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hyD : ∀ x, |y x| ≤ D) (hmL : ∀ x, |m x| ≤ L * (z x + C₀ * v x))
    (hsupp : ∀ x, m x ≠ 0 → χ x = 1)
    (hlim : Tendsto (fun l : ℝ => l ^ 2 * ∫ x, χ x ^ 2 * z x ^ 2 * Real.exp (-(l * v x)) ∂I)
      atTop (𝓝 0))
    (hvar : ∀ l : ℝ, 0 < l → ∫ x, (1 - Real.exp (-(l * v x))) * y x ∂I =
      -(l * ∫ x, Real.exp (-(l * v x)) * m x ∂I)) : ∫ x, y x ∂I = 0 := by
  sorry

end

section

open Set MeasureTheory Metric Filter

open scoped MeasureTheory ContDiff Topology

/-- For `n ≥ 1` there are arbitrarily small translations that move a Lipschitz image of a bounded planar set off a set of
`(n - 1)`-dimensional measure zero in a space of dimension `n + 1`. -/
theorem exists_translation_avoiding {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : μH[(n : ℝ) - 1] S = 0) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Bornology.IsBounded K)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1))} {C : NNReal}
    (hf : LipschitzOnWith C f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 1)), ‖v‖ < ε ∧ ∀ w ∈ K, f w + v ∉ S := by
  sorry

/-- **A disk avoids the singular set.**  Let `S` be a closed set of `(n - 1)`-dimensional measure zero in a
space of dimension `n + 1`, `n ≥ 1`.  A smooth disk in the open set `B` whose boundary circle does not meet `S`
can be changed a little, away from the circle, so that it stays in `B` and avoids `S`. -/
theorem exists_disk_avoiding {n : ℕ} (hn : 1 ≤ n) {S B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : μH[(n : ℝ) - 1] S = 0) (hSc : IsClosed S) (hB : IsOpen B)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1))} (hf : ContDiff ℝ ∞ f)
    (hfB : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∈ B)
    (hcirc : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f w ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (n + 1)), ContDiff ℝ ∞ g ∧
      (∃ r < 1, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, r ≤ ‖w‖ → g w = f w) ∧
      ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g w ∈ B ∧ g w ∉ S ∧ ‖g w - f w‖ < ε := by
  sorry

end

section

open Set MeasureTheory Filter

open scoped MeasureTheory Topology

/-- **Ordered sheets.**  A closed subset of `B × [a, b]` whose projection to the connected base `B` is
a local homeomorphism is a finite union of graphs `u 0 < u 1 < ...` of continuous functions. -/
theorem exists_ordered_sheets {B : Type*} [TopologicalSpace B] [T2Space B] [ConnectedSpace B]
    {a b : ℝ} {E : Set (B × ℝ)} (hne : E.Nonempty) (hE : IsClosed E)
    (hconf : ∀ p ∈ E, p.2 ∈ Icc a b) (hloc : IsLocalHomeomorph fun p : E => p.1.1) :
    ∃ (Q : ℕ) (u : Fin Q → B → ℝ), 0 < Q ∧ (∀ j, Continuous (u j)) ∧
      (∀ i j, i < j → ∀ y, u i y < u j y) ∧ E = {p | ∃ j, p.2 = u j p.1} := by
  sorry

section Shadow

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end Shadow

/-- **The base stays connected.**  In dimension `n ≥ 2` a convex set with interior points stays path connected if
a set of `(n - 1)`-dimensional measure zero is removed. -/
theorem isPathConnected_diff_of_null {n : ℕ} (hn : 2 ≤ n) {P G : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex ℝ P) (hint : (interior P).Nonempty) (hG : μH[(n : ℝ) - 1] G = 0) :
    IsPathConnected (P \ G) := by
  sorry

end

section

open MeasureTheory Set Filter Topology Polynomial

variable {Y : Type*} [MeasurableSpace Y]

/-- **The polynomial family is continuous in volume** (Proposition 5.2, upper estimate).  Let `μ` be a finite
measure on the base `Y`, the area of `G`, and let `τ` be the height shift.  At every coefficient vector `v ≠ 0`
the volume of the symmetric difference of the sets for `w` and `v` tends to zero as `w → v`. -/
theorem tendsto_volume_polyPhase {p : ℕ} (μ : Measure Y) [IsFiniteMeasure μ] {τ : Y → ℝ}
    (hτ : Measurable τ) (T : ℝ) {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    Tendsto (fun w => (μ.prod (volume : Measure ℝ)) (symmDiff (polyPhase τ T w) (polyPhase τ T v)))
      (𝓝 v) (𝓝 0) := by
  sorry

/-- **Opposite coefficients give complementary sets**: for `v ≠ 0` the sets for `v` and `-v` are complementary in
the end `Y × [0, T]`, up to a null set. -/
theorem polyPhase_neg_ae_eq {p : ℕ} (μ : Measure Y) [SFinite μ] {τ : Y → ℝ} (hτ : Measurable τ) (T : ℝ)
    {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    polyPhase τ T (-v) =ᵐ[μ.prod (volume : Measure ℝ)] ((univ ×ˢ Icc 0 T) \ polyPhase τ T v : Set (Y × ℝ)) := by
  sorry

end

section

open MeasureTheory Set Filter

open scoped ContDiff Topology

/-- **The variation of the slice areas.**  Let `a` be integrable on `(0, T)` and suppose `∫ φ' a ≤ P` for all
smooth functions `φ` with compact support in `(0, T)` and `|φ| ≤ 1`.  Then the values of `a` at almost all pairs
of heights differ by at most `P`. -/
theorem abs_sub_le_of_test {a : ℝ → ℝ} {T P : ℝ} (ha : IntegrableOn a (Ioo 0 T))
    (hP : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∀ s, |φ s| ≤ 1) → ∫ s in Ioo 0 T, deriv φ s * a s ≤ P) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ᵐ s' ∂(volume.restrict (Ioo 0 T)), |a s - a s'| ≤ P := by
  sorry

/-- **Lower bound for the perimeter from test fields.**  Let `A` be the area of the base, `T` the length of the
cylinder and `a s ∈ [0, A]` the area of the slice at height `s` of a set with half of the volume,
`∫ a = A T / 2`.  Suppose that a slice with area between `η` and `A - η`, `0 < η < A / 2`, has perimeter `p s` at
least `c > 0`, that `∫ p ≤ P`, and that `∫ φ' a ≤ P` for all smooth functions `φ` with compact support in `(0, T)`
and `|φ| ≤ 1`, as the vertical fields `φ(s) ∂_s` give.  If `T > A² / (c (A / 2 - η))`, then `P ≥ A - 2 η`. -/
theorem perimeter_ge_of_test {A η c T P : ℝ} (hη : 0 < η) (hηA : η < A / 2) (hc : 0 < c)
    (hT : A ^ 2 / (c * (A / 2 - η)) < T) {a p : ℝ → ℝ} (ha : Measurable a)
    (hp : IntegrableOn p (Icc 0 T)) (ha0 : ∀ s ∈ Icc 0 T, 0 ≤ a s) (haA : ∀ s ∈ Icc 0 T, a s ≤ A)
    (hp0 : ∀ s ∈ Icc 0 T, 0 ≤ p s) (hhalf : ∫ s in Icc 0 T, a s = A * T / 2)
    (hP : ∫ s in Icc 0 T, p s ≤ P)
    (hiso : ∀ s ∈ Icc 0 T, η ≤ a s → a s ≤ A - η → c ≤ p s)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∀ s, |φ s| ≤ 1) → ∫ s in Ioo 0 T, deriv φ s * a s ≤ P) : A - 2 * η ≤ P := by
  sorry

end

section

open MeasureTheory Set Filter Topology Polynomial

/-- **The one-dimensional perimeter of a polynomial set.**  Let `Q` be a nonzero polynomial.  For every `C¹`
function `φ` with support in `(0, T)` and `|φ| ≤ 1` the integral of `φ'` over the part of `(0, T)` where `Q` is
negative is at most the number of the zeros of `Q` in `(0, T)`. -/
theorem integral_deriv_le_ncard {Q : ℝ[X]} (hQ : Q ≠ 0) {T : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : Function.support φ ⊆ Ioo 0 T) (hbd : ∀ s, |φ s| ≤ 1) :
    ∫ s in {s | s ∈ Ioo 0 T ∧ Q.eval s < 0}, deriv φ s ≤ ({s | Q.IsRoot s ∧ s ∈ Ioo 0 T}.ncard : ℝ) := by
  sorry

/-- **The horizontal slices of the polynomial family** (Proposition 5.2, upper estimate).  Let the base `Y`
with its finite area measure `μ` be the disjoint union of finitely many pieces `B i` of area at most `A`, and let
the height shift be the constant `t i` on `B i`, with pairwise disjoint intervals `(t i, t i + T)`.  Let `φ` be a
vertical test function: `φ y` is `C¹` with support in `(0, T)`, and `|φ| ≤ 1`.  Then the integral of `∂_s φ` over
the set `{P_v (s + τ) < 0}`, `v ≠ 0`, is at most `p A`. -/
theorem integral_polyPhase_le {Y ι : Type*} [MeasurableSpace Y] {p : ℕ} (μ : Measure Y) [IsFiniteMeasure μ]
    (I : Finset ι) {B : ι → Set Y} (hB : ∀ i ∈ I, MeasurableSet (B i))
    (hBd : (I : Set ι).PairwiseDisjoint B) (hBu : ⋃ i ∈ I, B i = univ) {τ : Y → ℝ} (hτ : Measurable τ)
    {t : ι → ℝ} (hτt : ∀ i ∈ I, ∀ y ∈ B i, τ y = t i) {T A : ℝ}
    (hJ : (I : Set ι).PairwiseDisjoint fun i => Ioo (t i) (t i + T)) (hA0 : 0 ≤ A)
    (hA : ∀ i ∈ I, (μ (B i)).toReal ≤ A) {φ : Y → ℝ → ℝ} (hφ : ∀ y, ContDiff ℝ 1 (φ y))
    (hsupp : ∀ y, Function.support (φ y) ⊆ Ioo 0 T) (hbd : ∀ y s, |φ y s| ≤ 1)
    (hint : Integrable (fun q : Y × ℝ => deriv (φ q.1) q.2) (μ.prod (volume : Measure ℝ)))
    {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    ∫ q in polyPhase τ T v, deriv (φ q.1) q.2 ∂(μ.prod (volume : Measure ℝ)) ≤ p * A := by
  sorry

end

section

open MeasureTheory Set Filter Topology

/-- **The polynomial family along an odd map.**  Let the base `Y` have finite area, and let `v` be a continuous map from the double cover `X` with deck
transformation `τ` to the coefficient vectors, with `v x ≠ 0` and `v (τ x) = - v x`.  Then the sets
`{P_{v x} (s + σ) < 0}` of the product end `Y × [0, T]` are complementary at opposite points up to null sets, and
they depend continuously in volume on `x`. -/
theorem polyPhase_odd_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] {p : ℕ} (μ : Measure Y)
    [IsFiniteMeasure μ] {σ : Y → ℝ} (hσ : Measurable σ) (T : ℝ) {τ : X → X} {v : X → Fin (p + 1) → ℝ}
    (hv : Continuous v) (hv0 : ∀ x, v x ≠ 0) (hodd : ∀ x, v (τ x) = -v x) :
    (∀ x, (polyPhase σ T (v (τ x)) : Set (Y × ℝ)) =ᵐ[μ.prod (volume : Measure ℝ)]
      ((univ ×ˢ Icc 0 T) \ polyPhase σ T (v x) : Set (Y × ℝ))) ∧
    ∀ x, Tendsto (fun y => (μ.prod (volume : Measure ℝ))
      (symmDiff (polyPhase σ T (v y)) (polyPhase σ T (v x)))) (𝓝 x) (𝓝 0) := by
  sorry

/-- **Gluing of phase families.**  Let the region `U` be divided by the measurable set `A`.  Let `E` and `F` be
families of measurable sets over the double cover `X` with deck transformation `τ`, such that opposite points
have complementary sets in `U ∩ A`, respectively `U \ A`, up to null sets, and such that the families are
continuous in volume there.  Then the family that is `E x` in `A` and `F x` outside `A` has the same properties
in `U`. -/
theorem glue_phases {X P : Type*} [TopologicalSpace X] [MeasurableSpace P] (μ : Measure P) {τ : X → X}
    {A U : Set P} (hA : MeasurableSet A) {E F : X → Set P} (hE : ∀ x, MeasurableSet (E x))
    (hF : ∀ x, MeasurableSet (F x))
    (hEodd : ∀ x, (E (τ x) ∩ (U ∩ A) : Set P) =ᵐ[μ] ((U ∩ A) \ E x : Set P))
    (hFodd : ∀ x, (F (τ x) ∩ (U \ A) : Set P) =ᵐ[μ] ((U \ A) \ F x : Set P))
    (hEcont : ∀ x, Tendsto (fun y => μ (symmDiff (E y) (E x) ∩ (U ∩ A))) (𝓝 x) (𝓝 0))
    (hFcont : ∀ x, Tendsto (fun y => μ (symmDiff (F y) (F x) ∩ (U \ A))) (𝓝 x) (𝓝 0)) :
    (∀ x, MeasurableSet (E x ∩ A ∪ F x \ A)) ∧
      (∀ x, ((E (τ x) ∩ A ∪ F (τ x) \ A) ∩ U : Set P) =ᵐ[μ] (U \ (E x ∩ A ∪ F x \ A) : Set P)) ∧
      ∀ x, Tendsto (fun y => μ (symmDiff (E y ∩ A ∪ F y \ A) (E x ∩ A ∪ F x \ A) ∩ U)) (𝓝 x) (𝓝 0) := by
  sorry

end

section

open Filter Topology Set

/-- **The Cauchy criterion for the product widths** (end of the proof of Lemma 4.2).  Let `w i ∈ [0, B]` be the
`p`-width for the smoothing `i`, and let the filter `l` stand for finer and finer smoothings.  Suppose that for
every small `r` and every `ε > 0` any two sufficiently fine smoothings satisfy
`w j ≤ (1 + ε) w i + C (r ^ (7 - α) + T r ^ (6 - α))`, `α < 6`, as the gluing estimate gives.  Then `w` converges
along `l`, so the limit is the same for all sequences of finer and finer smoothings. -/
theorem exists_limit_of_comparison {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℝ} {B C T α r₀ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwB : ∀ i, w i ≤ B) (hα : α < 6) (hr₀ : 0 < r₀)
    (h : ∀ r ∈ Ioo 0 r₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in l ×ˢ l,
      w q.2 ≤ (1 + ε) * w q.1 + C * (r ^ (7 - α) + T * r ^ (6 - α))) :
    ∃ b ∈ Icc 0 B, Tendsto w l (𝓝 b) := by
  sorry

end

section

open Set MeasureTheory Filter Topology

open scoped MeasureTheory

/-- **A definite sign** (proof of Lemma 2.3).  Let `D` be a convex set with interior points in a space of
dimension `n ≥ 2`, for example a ball or a half ball, and let `u` be continuous on `D`.  If all zeros of `u` in
`D` lie in a set of `(n - 1)`-dimensional measure zero, then `u ≥ 0` on `D` or `u ≤ 0` on `D`. -/
theorem sign_of_zeros_subset_null {n : ℕ} (hn : 2 ≤ n) {D G : Set (EuclideanSpace ℝ (Fin n))}
    (hD : Convex ℝ D) (hint : (interior D).Nonempty) (hG : μH[(n : ℝ) - 1] G = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u D) (hz : ∀ y ∈ D, u y = 0 → y ∈ G) :
    (∀ y ∈ D, 0 ≤ u y) ∨ ∀ y ∈ D, u y ≤ 0 := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Module VectorField Metric

open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **The divergence theorem** for smooth fields with compact support in the interior. -/
theorem integral_divergence_eq_zero {X : Field n M} (hX : FieldSmoothOn ∞ X univ) {K : Set M}
    (hK : IsCompact K) (hKi : ∀ y ∈ K, y ∉ (𝓡∂ (n + 1)).boundary M) (hX0 : ∀ y ∉ K, X y = 0) :
    ∫ y, divergence X y ∂μHE[n + 1] = 0 := by
  sorry

/-- The perimeter of the complement of a measurable set in `U` is at most the perimeter of the set. -/
theorem perimeter_le_of_compl {E F U : Set M} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hU : MeasurableSet U) (hEF : (F ∩ U : Set M) =ᵐ[μHE[n + 1]] (U \ E : Set M)) :
    perimeter n F U ≤ perimeter n E U := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module

open scoped ContDiff

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **The parity cover** (a topological part of Lemma 2.4).  For finitely many disjoint walls `S i` there are a covering space `p : N → M`
with `2 ^ k` sheets and signs `τ u i` for `u ∈ N` with the following properties.
* `N` is a Hausdorff space, and compact if `M` is.  If `M` is compact and connected, each connected component of `N` is itself a covering
  space of `M`.
* Over the interior points of `M` outside all walls the signs are locally constant, and they number the sheets.  So every connected open
  set of such points lifts to `N`.  At the other points of `N` the values of `τ` mean nothing.
* Near a point of the regular part of `S i` in the interior of `M`, and near a point of its regular boundary, the complement of `S i` consists
  of two connected sides, and `τ · i` is `1` over the interior points of one of them and `-1` over those of the other.
* Near a touching point in the regular part there is a connected side whose closure contains all points of `S i` nearby.  `τ · i` has one
  value over its interior points and the opposite value over those of the rest, the pinched side, which can be empty.
* The lifted regular part of `S i` has a continuous unit normal `ν`, which points over interior points to the side `τ · i = 1`.
* The points of `N` over the regular part of `S i` correspond to the pairs of a unit normal of `S i` and of `k - 1` further signs `θ`, which
  are locally constant over `S i`.  So they correspond to `2 ^ (k - 1)` copies of the normal double cover. -/
theorem exists_parity_cover [NeZero n] {k : ℕ} {S : Fin k → Set M} (hS : ∀ i, IsWall n (S i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (p : N → M) (τ : N → Fin k → ℤˣ), IsCoveringMap p ∧
      T2Space N ∧ (CompactSpace M → CompactSpace N) ∧
      (CompactSpace M → ConnectedSpace M → ∀ u₀, IsCoveringMap (fun u : connectedComponent u₀ => p u) ∧
        ∀ y, ∃ u ∈ connectedComponent u₀, p u = y) ∧
      (∀ y, Nat.card (p ⁻¹' {y}) = 2 ^ k) ∧
      (∀ u, p u ∉ (𝓡∂ (n + 1)).boundary M → (∀ i, p u ∉ S i) → ∀ᶠ w in 𝓝 u, τ w = τ u) ∧
      (∀ y, y ∉ (𝓡∂ (n + 1)).boundary M → (∀ i, y ∉ S i) → ∀ ε, ∃! u, p u = y ∧ τ u = ε) ∧
      (∀ i u, p u ∈ reg n (S i) → (p u ∈ (𝓡∂ (n + 1)).boundary M → p u ∈ regBoundary n (S i)) → ∃ U ∈ 𝓝 u, ∃ P R : Set M,
        IsOpen P ∧ IsOpen R ∧ IsPreconnected P ∧ IsPreconnected R ∧ Disjoint P R ∧ p u ∈ closure P ∧ p u ∈ closure R ∧
        P ∪ R ∈ 𝓝[(S i)ᶜ] (p u) ∧
        ∀ w ∈ U, p w ∉ (𝓡∂ (n + 1)).boundary M → (∀ j, p w ∉ S j) → (p w ∈ P → τ w i = 1) ∧ (p w ∈ R → τ w i = -1)) ∧
      (∀ i u, p u ∈ regInterior n (S i) → p u ∈ (𝓡∂ (n + 1)).boundary M → ∃ U ∈ 𝓝 u, ∃ P R : Set M,
        IsOpen P ∧ IsOpen R ∧ IsPreconnected P ∧ Disjoint P R ∧ (∀ᶠ y in 𝓝[S i] (p u), y ∈ closure P) ∧
        P ∪ R ∈ 𝓝[(S i)ᶜ] (p u) ∧ ∃ δ : ℤˣ,
        ∀ w ∈ U, p w ∉ (𝓡∂ (n + 1)).boundary M → (∀ j, p w ∉ S j) → (p w ∈ P → τ w i = δ) ∧ (p w ∈ R → τ w i = -δ)) ∧
      ∀ i, ∃ (ν : ∀ u : N, TangentSpace (𝓡∂ (n + 1)) (p u)) (θ : N → Fin k → ℤˣ),
        ContinuousOn (fun u => (⟨p u, ν u⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (p ⁻¹' reg n (S i)) ∧
        (∀ u, p u ∈ reg n (S i) → ‖ν u‖ = 1 ∧ ∀ v ∈ tangentPlane n (S i) (p u), inner ℝ (ν u) v = 0) ∧
        (∀ u, p u ∉ (𝓡∂ (n + 1)).boundary M → p u ∈ reg n (S i) → ∀ δ : ℤˣ, ∃ U ∈ 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ U,
          p w = (extChartAt (𝓡∂ (n + 1)) (p u)).symm (extChartAt (𝓡∂ (n + 1)) (p u) (p u) +
            t • (((δ : ℤ) : ℝ) • (show Euc (n + 1) from ν u))) → τ w i = δ) ∧
        (∀ u, p u ∈ S i → ∀ᶠ w in 𝓝 u, ∀ j, j ≠ i → θ w j = θ u j) ∧
        ∀ y ∈ reg n (S i), ∀ v : TangentSpace (𝓡∂ (n + 1)) y, ‖v‖ = 1 → (∀ w ∈ tangentPlane n (S i) y, inner ℝ v w = 0) →
          ∀ c : Fin k → ℤˣ, ∃! u, (⟨p u, ν u⟩ : TangentBundle (𝓡∂ (n + 1)) M) = ⟨y, v⟩ ∧ ∀ j, j ≠ i → θ u j = c j := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module

open scoped ContDiff ENNReal

section Glue

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

end Glue

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **Two-sidedness near every point.**  Let `S` be closed, with a singular set of `(n - 1)`-dimensional measure zero.
Then every point of `M` has a neighborhood in which the regular part of `S`, which is minimal by definition, has a continuous unit normal. -/
theorem exists_local_normal {S : Set M} (hS : IsClosed S) (hsing : μH[(n : ℝ) - 1] (sing n S) = 0) (x : M) :
    ∃ (W : Set M) (ν : Field n M), IsOpen W ∧ x ∈ W ∧
      ContinuousOn (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n S ∩ W) ∧
      ∀ q ∈ reg n S ∩ W, ‖ν q‖ = 1 ∧ ∀ v ∈ tangentPlane n S q, inner ℝ (ν q) v = 0 := by
  sorry

end

section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module

open scoped ContDiff

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

/-- **Common regular points** (proof of Lemma 2.3).  Let `n ≥ 2`, and let two hypersurfaces meet near a common regular point `x` only in a set of
`(n - 1)`-dimensional measure zero.  Then `x` is a regular boundary point of both or of none, and the second hypersurface lies
near `x` on one side of the first. -/
theorem liesOnOneSide_of_reg [NeZero n] (hn : 2 ≤ n) {S S' U : Set M} {x : M} (hx : x ∈ reg n S) (hx' : x ∈ reg n S')
    (hU : U ∈ 𝓝 x) (hnull : μH[(n : ℝ) - 1] (S ∩ S' ∩ U) = 0) :
    (x ∈ regBoundary n S ↔ x ∈ regBoundary n S') ∧ LiesOnOneSide (n := n) S S' x := by
  sorry

end

end FreeBoundaryYau
