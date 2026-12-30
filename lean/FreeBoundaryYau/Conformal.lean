-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Contact
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Conformal change of the metric

The divergence along a plane and the mean curvature under a conformal change of the metric: the first
divergence identity of Section 4.3 and the curvature shift of Remark 3.2.
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The trace of a linear map over a subspace can be computed in every orthonormal basis of it. -/
theorem sum_inner_eq_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E) (T : Submodule ℝ E) {c : Fin (finrank ℝ T) → E}
    (hc : Orthonormal ℝ c) (hcT : ∀ i, c i ∈ T) :
    ∑ i, inner ℝ (L (c i)) (c i) =
      ∑ i, inner ℝ (L (stdOrthonormalBasis ℝ T i : E)) (stdOrthonormalBasis ℝ T i : E) := by
  let c' : Fin (finrank ℝ T) → T := fun i => ⟨c i, hcT i⟩
  have hc' : Orthonormal ℝ c' := by
    refine ⟨fun i => hc.1 i, fun i j hij => ?_⟩
    exact hc.2 hij
  let b : OrthonormalBasis (Fin (finrank ℝ T)) ℝ T := OrthonormalBasis.mk hc'
    (by rw [hc'.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])
  let A : T →ₗ[ℝ] T := T.orthogonalProjectionOnto.toLinearMap ∘ₗ L ∘ₗ T.subtype
  have hA : ∀ t : T, inner ℝ (A t) t = inner ℝ (L (t : E)) (t : E) := fun t => by
    have h := T.starProjection_inner_eq_zero (L (t : E)) (t : E) t.2
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have h1 := LinearMap.trace_eq_sum_inner A b
  have h2 := LinearMap.trace_eq_sum_inner A (stdOrthonormalBasis ℝ T)
  calc ∑ i, inner ℝ (L (c i)) (c i) = ∑ i, inner ℝ (b i) (A (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbi : b i = c' i := by simp [b]
        rw [real_inner_comm (A (b i)) (b i), hA, hbi]
    _ = ∑ i, inner ℝ (stdOrthonormalBasis ℝ T i) (A (stdOrthonormalBasis ℝ T i)) := h1.symm.trans h2
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, hA]

/-- **The Koszul formula** for the Levi-Civita connection. -/
theorem inner_nabla_koszul [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] {X Y Z : Field n M} {x : M}
    (hX : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x)
    (hY : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x)
    (hZ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x) :
    inner ℝ (nabla Y x (X x)) (Z x) =
      (mvfderiv (𝓡∂ (n + 1)) (fun y => inner ℝ (Y y) (Z y)) x (X x)
        + mvfderiv (𝓡∂ (n + 1)) (fun y => inner ℝ (Z y) (X y)) x (Y x)
        - mvfderiv (𝓡∂ (n + 1)) (fun y => inner ℝ (X y) (Y y)) x (Z x)
        - inner ℝ (Y x) (VectorField.mlieBracket (𝓡∂ (n + 1)) X Z x)
        - inner ℝ (Z x) (VectorField.mlieBracket (𝓡∂ (n + 1)) Y X x)
        + inner ℝ (X x) (VectorField.mlieBracket (𝓡∂ (n + 1)) Z Y x)) / 2 := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  exact CovariantDerivative.leviCivitaConnection_apply_inner (𝓡∂ (n + 1)) hX hY hZ

theorem mdifferentiableAt_inner [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] {X Y : Field n M} {x : M}
    (hX : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x)
    (hY : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x) :
    MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun y => (inner ℝ (X y) (Y y) : ℝ)) x := by
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x) := .of_le (n := ∞) (by simp)
  exact MDifferentiableAt.inner_bundle hX hY

/-- The difference of the two Levi-Civita connections. -/
theorem inner_nabla_conformal (B₁ B₂ : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x))
    (h₁ : letI := B₁; IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x))
    (h₂ : letI := B₂; IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
      (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)) {Φ : M → ℝ}
    (hΦ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ Φ)
    (hconf : ∀ (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x),
      (letI := B₂; inner ℝ v w) = Real.exp (2 * Φ x) * (letI := B₁; inner ℝ v w)) {X : Field n M}
    {x : M} (hX : FieldSmoothAt ∞ X x) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (letI := B₁; inner ℝ (letI := B₂; letI := h₂; nabla X x v) w) =
      (letI := B₁; letI := h₁; inner ℝ (nabla X x v) w)
        + mvfderiv (𝓡∂ (n + 1)) Φ x v * (letI := B₁; inner ℝ (X x) w)
        + mvfderiv (𝓡∂ (n + 1)) Φ x (X x) * (letI := B₁; inner ℝ v w)
        - mvfderiv (𝓡∂ (n + 1)) Φ x w * (letI := B₁; inner ℝ v (X x)) := by
  set V : Field n M := FiberBundle.extend (Euc (n + 1)) v with hV
  set Y : Field n M := FiberBundle.extend (Euc (n + 1)) w with hY
  have hVx : V x = v := FiberBundle.extend_apply_self ..
  have hYx : Y x = w := FiberBundle.extend_apply_self ..
  have hVd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := FiberBundle.mdifferentiableAt_extend ..
  have hYd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := FiberBundle.mdifferentiableAt_extend ..
  have hXd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x := hX.mdifferentiableAt (by simp)
  have k₁ := (letI := B₁; letI := h₁; inner_nabla_koszul hVd hXd hYd)
  have k₂ := (letI := B₂; letI := h₂; inner_nabla_koszul hVd hXd hYd)
  -- derivatives of the inner products of the second metric
  have hΦd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) Φ x := (hΦ x).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) (fun y => Real.exp (2 * Φ y)) x :=
    (ContMDiffAt.comp (g := fun t : ℝ => Real.exp (2 * t)) x
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (2 * t)).contMDiff.contMDiffAt
      (hΦ x)).mdifferentiableAt (by simp)
  have hEd : ∀ u, mvfderiv (𝓡∂ (n + 1)) (fun y => Real.exp (2 * Φ y)) x u =
      Real.exp (2 * Φ x) * 2 * mvfderiv (𝓡∂ (n + 1)) Φ x u := by
    intro u
    have h0 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * Φ x) * 2) (Φ x) := by
      simpa using ((hasDerivAt_id (Φ x)).const_mul 2).exp
    rw [mvfderiv_comp_real (g := fun t : ℝ => Real.exp (2 * t)) h0.differentiableAt hΦd, h0.deriv]
  have hprod : ∀ (P Q : Field n M),
      MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
        (fun y => (⟨y, P y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x →
      MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent
        (fun y => (⟨y, Q y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) x → ∀ u,
      mvfderiv (𝓡∂ (n + 1)) (fun y => (letI := B₂; inner ℝ (P y) (Q y))) x u =
        Real.exp (2 * Φ x) * (mvfderiv (𝓡∂ (n + 1)) (fun y => (letI := B₁; inner ℝ (P y) (Q y))) x u
          + 2 * mvfderiv (𝓡∂ (n + 1)) Φ x u * (letI := B₁; inner ℝ (P x) (Q x))) := by
    intro P Q hP hQ u
    have hi := (letI := B₁; letI := h₁; mdifferentiableAt_inner hP hQ)
    have hf : (fun y => (letI := B₂; inner ℝ (P y) (Q y))) =
        fun y => Real.exp (2 * Φ y) * (letI := B₁; inner ℝ (P y) (Q y)) := by
      funext y
      exact hconf y _ _
    rw [hf, mvfderiv_fun_mul hE hi]
    change Real.exp (2 * Φ x) *
        mvfderiv (𝓡∂ (n + 1)) (fun y => (letI := B₁; (inner ℝ (P y) (Q y) : ℝ))) x u +
      (letI := B₁; (inner ℝ (P x) (Q x) : ℝ)) *
        mvfderiv (𝓡∂ (n + 1)) (fun y => Real.exp (2 * Φ y)) x u = _
    rw [hEd]
    ring
  rw [hprod X Y hXd hYd, hprod Y V hYd hVd, hprod V X hVd hXd] at k₂
  simp only [hconf] at k₂
  rw [hVx, hYx] at k₁ k₂
  have hpos := Real.exp_pos (2 * Φ x)
  have hsymm : ∀ a b : TangentSpace (𝓡∂ (n + 1)) x,
      (letI := B₁; inner ℝ a b) = (letI := B₁; (inner ℝ b a : ℝ)) := fun a b =>
    (letI := B₁; real_inner_comm b a)
  refine mul_left_cancel₀ hpos.ne' (k₂.trans ?_)
  rw [k₁, hsymm w v]
  ring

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
  have hfd : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  set r : ℝ := Real.exp (Φ x) with hr
  have hr2 : r * r = Real.exp (2 * Φ x) := by rw [hr, ← Real.exp_add]; ring_nf
  -- an orthonormal basis of `T` for the second metric, rescaled to the first metric
  set b : Fin (finrank ℝ T) → TangentSpace (𝓡∂ (n + 1)) x :=
    fun i => (letI := B₂; (stdOrthonormalBasis ℝ T i : TangentSpace (𝓡∂ (n + 1)) x)) with hb
  have hbT : ∀ i, b i ∈ T := fun i => (letI := B₂; (stdOrthonormalBasis ℝ T i).2)
  have hbo : ∀ i j, (letI := B₂; (inner ℝ (b i) (b j) : ℝ)) = if i = j then 1 else 0 := by
    intro i j
    exact (letI := B₂; (orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ T).orthonormal i j))
  have hco : ∀ i j, (letI := B₁; (inner ℝ (r • b i) (r • b j) : ℝ)) = if i = j then 1 else 0 := by
    intro i j
    have h1 : (letI := B₁; (inner ℝ (r • b i) (r • b j) : ℝ)) =
        r * r * (letI := B₁; (inner ℝ (b i) (b j) : ℝ)) := by
      letI := B₁
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h1, hr2, ← hconf, hbo]
  have hdiv₂ : (letI := B₂; letI := h₂; divAlong X x T) =
      ∑ i, (letI := B₁; (inner ℝ (letI := B₂; letI := h₂; nabla X x (r • b i)) (r • b i) : ℝ)) := by
    have h1 : (letI := B₂; letI := h₂; divAlong X x T) =
        ∑ i, (letI := B₂; letI := h₂; (inner ℝ (nabla X x (b i)) (b i) : ℝ)) := rfl
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (letI := B₂; letI := h₂; nabla X x (r • b i)) =
        r • (letI := B₂; letI := h₂; nabla X x (b i)) := by
      letI := B₂
      letI := h₂
      simp only [← nablaL_apply, map_smul]
    rw [h2]
    refine (hconf x _ _).trans ?_
    letI := B₁
    rw [real_inner_smul_left, real_inner_smul_right, ← hr2]
    ring
  have hdiv₁ : (letI := B₁; letI := h₁; divAlong X x T) =
      ∑ i, (letI := B₁; letI := h₁; (inner ℝ (nabla X x (r • b i)) (r • b i) : ℝ)) := by
    letI := B₁
    letI := h₁
    exact (sum_inner_eq_of_orthonormal (nablaL X x) T (orthonormal_iff_ite.2 hco)
      fun i => T.smul_mem r (hbT i)).symm
  rw [hdiv₂, hdiv₁]
  have h3 : ∀ i, (letI := B₁; (inner ℝ (letI := B₂; letI := h₂; nabla X x (r • b i)) (r • b i) : ℝ)) =
      (letI := B₁; letI := h₁; (inner ℝ (nabla X x (r • b i)) (r • b i) : ℝ))
        + mvfderiv (𝓡∂ (n + 1)) Φ x (X x) := by
    intro i
    rw [inner_nabla_conformal B₁ B₂ h₁ h₂ hΦ hconf hX, hco i i, if_pos rfl]
    have hsymm : (letI := B₁; (inner ℝ (X x) (r • b i) : ℝ)) =
        (letI := B₁; (inner ℝ (r • b i) (X x) : ℝ)) := (letI := B₁; real_inner_comm _ _)
    rw [hsymm]
    ring
  simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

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
  have hE : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => Real.exp (-Φ y)) x :=
    ContMDiffAt.comp (g := fun t : ℝ => Real.exp (-t)) x
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-t)).contMDiff.contMDiffAt (hΦ x)
  rw [divAlong_conformal B₁ B₂ h₁ h₂ hΦ hconf (FieldSmoothAt.smul hE hν) T, map_smul, smul_eq_mul]
  have h1 : (letI := B₁; letI := h₁; divAlong (fun y => Real.exp (-Φ y) • ν y) x T) =
      Real.exp (-Φ x) * (letI := B₁; letI := h₁; divAlong ν x T) := by
    letI := B₁
    letI := h₁
    unfold divAlong
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nabla_smul hE hν, inner_add_left, inner_smul_left, inner_smul_left,
      hT _ (stdOrthonormalBasis ℝ T i).2, mul_zero, add_zero]
    rfl
  rw [h1]
  ring

end FreeBoundaryYau
