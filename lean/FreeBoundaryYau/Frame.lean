-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth orthonormal frames and the smoothness of `⟨∇_X Z, Y⟩`
-/

@[expose] public section

open Set Filter Topology Bundle Manifold InnerProductSpace
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

theorem FieldSmoothOn.at {k : ℕ∞ω} {X : Field n M} {U : Set M} (h : FieldSmoothOn k X U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) : FieldSmoothAt k X x :=
  h.contMDiffAt (hU.mem_nhds hx)

theorem FieldSmoothAt.innerField {k : ℕ∞} {X Y : Field n M} {x : M} (hX : FieldSmoothAt k X x)
    (hY : FieldSmoothAt k Y x) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) k (fun y => inner ℝ (X y) (Y y)) x := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) k (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by exact_mod_cast le_top)
  exact ContMDiffAt.inner_bundle hX hY

theorem FieldSmoothAt.smul {k : ℕ∞ω} {f : M → ℝ} {X : Field n M} {x : M}
    (hf : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) k f x) (hX : FieldSmoothAt k X x) :
    FieldSmoothAt k (fun y => f y • X y) x :=
  ContMDiffAt.smul_section hf hX

theorem FieldSmoothAt.sum {k : ℕ∞ω} {ι : Type*} {s : Finset ι} {X : ι → Field n M} {x : M}
    (hX : ∀ i ∈ s, FieldSmoothAt k (X i) x) : FieldSmoothAt k (fun y => ∑ i ∈ s, X i y) x :=
  ContMDiffAt.sum_section hX

/-- Gram-Schmidt orthogonalization preserves smoothness of linearly independent fields. -/
theorem FieldSmoothAt.gramSchmidt {m : ℕ} {b : Fin m → Field n M} {x : M}
    (hb : ∀ i, FieldSmoothAt ∞ (b i) x) (hli : LinearIndependent ℝ fun i => b i x) (i : Fin m) :
    FieldSmoothAt ∞ (fun y => InnerProductSpace.gramSchmidt ℝ (fun j => b j y) i) x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h : (fun y => InnerProductSpace.gramSchmidt ℝ (fun j => b j y) i) = fun y =>
        b i y - ∑ j ∈ Finset.Iio i,
          (inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun j => b j y) j) (b i y) /
            inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun j => b j y) j)
              (InnerProductSpace.gramSchmidt ℝ (fun j => b j y) j)) •
            InnerProductSpace.gramSchmidt ℝ (fun j => b j y) j := by
      funext y
      rw [InnerProductSpace.gramSchmidt_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq]
      rfl
    rw [h]
    refine ContMDiffAt.sub_section (hb i) (FieldSmoothAt.sum fun j hj => ?_)
    have hj' := ih j (Finset.mem_Iio.1 hj)
    refine FieldSmoothAt.smul (((hj'.innerField (hb i)).div₀ (hj'.innerField hj')) ?_) hj'
    exact inner_self_ne_zero.2 (InnerProductSpace.gramSchmidt_ne_zero j hli)

/-- Every point has a neighborhood with a smooth orthonormal frame. -/
theorem exists_orthonormal_frame (x : M) :
    ∃ (U : Set M) (e : Fin (n + 1) → Field n M), IsOpen U ∧ x ∈ U ∧
      (∀ i, ∀ y ∈ U, FieldSmoothAt ∞ (e i) y) ∧ ∀ y ∈ U, Orthonormal ℝ fun i => e i y := by
  let t := trivializationAt (Euc (n + 1)) (TangentSpace (𝓡∂ (n + 1)) : M → Type _) x
  let b₀ := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hfr := t.isLocalFrameOn_localFrame_baseSet (𝓡∂ (n + 1)) ∞ b₀
  have hsm : ∀ i, ∀ y ∈ t.baseSet, FieldSmoothAt ∞ (t.localFrame b₀ i) y := fun i y hy =>
    hfr.contMDiffAt t.open_baseSet hy i
  have hli : ∀ y ∈ t.baseSet, LinearIndependent ℝ fun i => t.localFrame b₀ i y := fun y hy =>
    hfr.linearIndependent hy
  refine ⟨t.baseSet, fun i y => InnerProductSpace.gramSchmidtNormed ℝ
    (fun j => t.localFrame b₀ j y) i, t.open_baseSet, FiberBundle.mem_baseSet_trivializationAt' x,
    fun i y hy => ?_, fun y hy => InnerProductSpace.gramSchmidtNormed_orthonormal (hli y hy)⟩
  have hg := FieldSmoothAt.gramSchmidt (fun j => hsm j y hy) (hli y hy) i
  have hne : InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i ≠ 0 :=
    InnerProductSpace.gramSchmidt_ne_zero i (hli y hy)
  have hnorm : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
      (fun y => ‖InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i‖⁻¹) y := by
    have h1 := hg.innerField hg
    have h2 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => (Real.sqrt (inner ℝ
        (InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i)
        (InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i)))⁻¹) y := by
      have hpos : inner ℝ (InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i)
          (InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i) ≠ (0 : ℝ) :=
        inner_self_ne_zero.2 hne
      have h3 : ContDiffAt ℝ ∞ (fun r : ℝ => (Real.sqrt r)⁻¹) (inner ℝ
          (InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i)
          (InnerProductSpace.gramSchmidt ℝ (fun j => t.localFrame b₀ j y) i)) :=
        (Real.contDiffAt_sqrt hpos).inv
          (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne real_inner_self_nonneg hpos.symm))
      exact ContMDiffAt.comp (g := fun r : ℝ => (Real.sqrt r)⁻¹) y h3.contMDiffAt h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact FieldSmoothAt.smul hnorm hg

/-- For smooth fields the function `⟨∇_X Z, Y⟩` is smooth. -/
theorem contMDiffAt_nabla_inner {X Y Z : Field n M} {U : Set M} (hU : IsOpen U)
    (hX : ∀ y ∈ U, FieldSmoothAt ∞ X y) (hY : ∀ y ∈ U, FieldSmoothAt ∞ Y y)
    (hZ : ∀ y ∈ U, FieldSmoothAt ∞ Z y) {x : M} (hx : x ∈ U) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => inner ℝ (nabla Z y (X y)) (Y y)) x := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold (𝓡∂ (n + 1)) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) ∞ M)
  have hd : ∀ {f : M → ℝ} {V : Field n M}, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ f x →
      FieldSmoothAt ∞ V x →
      ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => mvfderiv (𝓡∂ (n + 1)) f y (V y)) x :=
    fun hf hV => ContMDiffAt.mvfderiv hf hV (by simp)
  have hl : ∀ {V W : Field n M}, FieldSmoothAt ∞ V x → FieldSmoothAt ∞ W x →
      FieldSmoothAt ∞ (VectorField.mlieBracket (𝓡∂ (n + 1)) V W) x :=
    fun hV hW => ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hV hW (by simp)
  have hX' := hX x hx
  have hY' := hY x hx
  have hZ' := hZ x hx
  have h := ((((((hd (hZ'.innerField hY') hX').add (hd (hY'.innerField hX') hZ')).sub
    (hd (hX'.innerField hZ') hY')).sub (hZ'.innerField (hl hX' hY'))).sub (hY'.innerField (hl hZ' hX'))).add
    (hX'.innerField (hl hY' hZ'))).div_const 2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact CovariantDerivative.leviCivitaConnection_apply_inner (𝓡∂ (n + 1))
    ((hX y hy).mdifferentiableAt (by simp)) ((hZ y hy).mdifferentiableAt (by simp))
    ((hY y hy).mdifferentiableAt (by simp))

end FreeBoundaryYau
