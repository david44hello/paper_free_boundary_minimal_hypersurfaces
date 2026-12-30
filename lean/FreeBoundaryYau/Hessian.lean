-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Cutoff

/-!
# Gradients and Hessians of composed functions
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

/-- The covariant derivative depends only on the field near the point. -/
theorem nabla_congr {X Y : Field n M} {x : M} (hX : FieldSmoothAt ∞ X x)
    (h : ∀ᶠ y in 𝓝 x, X y = Y y) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    nabla X x v = nabla Y x v := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  have hX' : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc (n + 1)))
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := hX.mdifferentiableAt (by simp)
  have hY : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc (n + 1)))
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := by
    refine hX'.congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [hy]
  have h1 := (CovariantDerivative.leviCivitaConnection
    (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hX' hY univ_mem h
  exact congrArg (fun L => L v) h1

theorem nabla_sum {κ : Type*} {t : Finset κ} {X : κ → Field n M} {x : M}
    (hX : ∀ k ∈ t, FieldSmoothAt ∞ (X k) x) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    nabla (fun y => ∑ k ∈ t, X k y) x v = ∑ k ∈ t, nabla (X k) x v := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact nabla_eq_zero (Eventually.of_forall fun y => Finset.sum_empty) v
  | insert k t hk ih =>
    have h1 : (fun y => ∑ j ∈ insert k t, X j y) = fun y => X k y + ∑ j ∈ t, X j y := by
      funext y
      rw [Finset.sum_insert hk]
    rw [h1, Finset.sum_insert hk, nabla_add (hX k (Finset.mem_insert_self k t))
      (FieldSmoothAt.sum fun j hj => hX j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hX j (Finset.mem_insert_of_mem hj)]

section Functions

variable {e : Fin (n + 1) → Field n M} {V : Set M}

theorem mdifferentiableAt_sum {κ : Type*} {t : Finset κ} {q : κ → M → ℝ} {y : M}
    (hq : ∀ k ∈ t, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (q k) y) :
    MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z => ∑ k ∈ t, q k z) y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mdifferentiableAt_const
  | insert k t hk ih =>
    have h1 : (fun z => ∑ j ∈ insert k t, q j z) = fun z => q k z + ∑ j ∈ t, q j z := by
      funext z
      rw [Finset.sum_insert hk]
    rw [h1]
    exact (hq k (Finset.mem_insert_self k t)).add
      (ih fun j hj => hq j (Finset.mem_insert_of_mem hj))

theorem mvfderiv_sum {κ : Type*} {t : Finset κ} {q : κ → M → ℝ} {y : M}
    (hq : ∀ k ∈ t, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (q k) y)
    (v : TangentSpace (𝓡∂ (n + 1)) y) :
    mvfderiv (𝓡∂ (n + 1)) (fun z => ∑ k ∈ t, q k z) y v =
      ∑ k ∈ t, mvfderiv (𝓡∂ (n + 1)) (q k) y v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | insert k t hk ih =>
    have h1 : (fun z => ∑ j ∈ insert k t, q j z) = fun z => q k z + ∑ j ∈ t, q j z := by
      funext z
      rw [Finset.sum_insert hk]
    have h2 : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun z => ∑ j ∈ t, q j z) y :=
      mdifferentiableAt_sum fun j hj => hq j (Finset.mem_insert_of_mem hj)
    rw [h1, Finset.sum_insert hk, mvfderiv_fun_add (hq k (Finset.mem_insert_self k t)) h2,
      ← ih fun j hj => hq j (Finset.mem_insert_of_mem hj)]
    rfl

/-- The gradient of a sum. -/
theorem gradField_add {q q' : M → ℝ} {y : M} (hq : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) q y)
    (hq' : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) q' y) :
    gradField e (fun z => q z + q' z) y = gradField e q y + gradField e q' y := by
  simp only [gradField, mvfderiv_fun_add hq hq', ← Finset.sum_add_distrib, ← add_smul]
  rfl

theorem gradField_sum {κ : Type*} {t : Finset κ} {q : κ → M → ℝ} {y : M}
    (hq : ∀ k ∈ t, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (q k) y) :
    gradField e (fun z => ∑ k ∈ t, q k z) y = ∑ k ∈ t, gradField e (q k) y := by
  simp only [gradField, mvfderiv_sum hq, Finset.sum_smul]
  exact Finset.sum_comm

/-- The gradient of a composition. -/
theorem gradField_comp {g : ℝ → ℝ} {g' : ℝ} {q : M → ℝ} {y : M} (hg : HasDerivAt g g' (q y))
    (hq : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) q y) :
    gradField e (fun z => g (q z)) y = g' • gradField e q y := by
  simp only [gradField, mvfderiv_comp_real hg.differentiableAt hq, hg.deriv, Finset.smul_sum,
    smul_smul]

theorem hess_add (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) {q q' : M → ℝ}
    (hq : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ q y)
    (hq' : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ q' y) {y : M} (hy : y ∈ V)
    (v w : TangentSpace (𝓡∂ (n + 1)) y) :
    hess e (fun z => q z + q' z) y v w = hess e q y v w + hess e q' y v w := by
  have h1 := fieldSmoothAt_gradField (fun i => hesm i y hy) (hq y hy)
  have h2 := fieldSmoothAt_gradField (fun i => hesm i y hy) (hq' y hy)
  have h3 : nabla (gradField e (fun z => q z + q' z)) y v =
      nabla (fun z => gradField e q z + gradField e q' z) y v := by
    refine (nabla_congr (ContMDiffAt.add_section h1 h2) ?_ v).symm
    filter_upwards [hV.mem_nhds hy] with z hz
    exact (gradField_add ((hq z hz).mdifferentiableAt (by simp))
      ((hq' z hz).mdifferentiableAt (by simp))).symm
  rw [hess, h3, nabla_add h1 h2, inner_add_left]
  rfl

theorem hess_sum (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) {κ : Type*}
    {t : Finset κ} {q : κ → M → ℝ}
    (hq : ∀ k ∈ t, ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (q k) y) {y : M} (hy : y ∈ V)
    (v w : TangentSpace (𝓡∂ (n + 1)) y) :
    hess e (fun z => ∑ k ∈ t, q k z) y v w = ∑ k ∈ t, hess e (q k) y v w := by
  have h1 := fun k hk => fieldSmoothAt_gradField (fun i => hesm i y hy) (hq k hk y hy)
  have h3 : nabla (gradField e (fun z => ∑ k ∈ t, q k z)) y v =
      nabla (fun z => ∑ k ∈ t, gradField e (q k) z) y v := by
    refine (nabla_congr (FieldSmoothAt.sum h1) ?_ v).symm
    filter_upwards [hV.mem_nhds hy] with z hz
    exact (gradField_sum fun k hk => (hq k hk z hz).mdifferentiableAt (by simp)).symm
  rw [hess, h3, nabla_sum h1, sum_inner]
  rfl

/-- The Hessian of a composition. -/
theorem hess_comp (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) {q : M → ℝ}
    (hq : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ q y) {g g' : ℝ → ℝ} {g'' : ℝ}
    (hg : ∀ y ∈ V, HasDerivAt g (g' (q y)) (q y)) {y : M} (hy : y ∈ V)
    (heon : Orthonormal ℝ fun i => e i y)
    (hgs : ContDiffAt ℝ ∞ g' (q y)) (hg' : HasDerivAt g' g'' (q y))
    (v w : TangentSpace (𝓡∂ (n + 1)) y) :
    hess e (fun z => g (q z)) y v w = g' (q y) * hess e q y v w +
      g'' * (mvfderiv (𝓡∂ (n + 1)) q y v * mvfderiv (𝓡∂ (n + 1)) q y w) := by
  have h1 := fieldSmoothAt_gradField (fun i => hesm i y hy) (hq y hy)
  have h2 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => g' (q z)) y :=
    ContMDiffAt.comp (g := g') y hgs.contMDiffAt (hq y hy)
  have h3 : nabla (gradField e (fun z => g (q z))) y v =
      nabla (fun z => g' (q z) • gradField e q z) y v := by
    refine (nabla_congr (FieldSmoothAt.smul h2 h1) ?_ v).symm
    filter_upwards [hV.mem_nhds hy] with z hz
    exact (gradField_comp (hg z hz) ((hq z hz).mdifferentiableAt (by simp))).symm
  rw [hess, h3, nabla_smul h2 h1, mvfderiv_comp_real hg'.differentiableAt
    ((hq y hy).mdifferentiableAt (by simp)), hg'.deriv, inner_add_left, inner_smul_left,
    inner_smul_left, inner_gradField heon, hess]
  simp only [RCLike.conj_to_real]
  ring

end Functions

end FreeBoundaryYau
