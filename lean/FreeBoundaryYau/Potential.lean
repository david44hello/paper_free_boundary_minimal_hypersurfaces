-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Hessian
public import FreeBoundaryYau.Kernel
public import FreeBoundaryYau.Quadratic

/-!
# A potential that is large on a small set

Near a point `x` we use the chart composed with a linear map, so that the coordinates are
orthonormal at `x`.  A finite sum of kernels of squared distances in these coordinates can be added
to a function without destroying the trace estimate of the strict maximum principle.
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

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coordinates of a tangent vector in the family `e`, as a linear map of the model space. -/
def frameMap {x : M} (e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x) :
    Euc (n + 1) →L[ℝ] Euc (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => inner ℝ (e i) (show TangentSpace (𝓡∂ (n + 1)) x from v)
      map_add' := fun v w => by
        ext i
        exact inner_add_right (e i) (show TangentSpace (𝓡∂ (n + 1)) x from v) w
      map_smul' := fun r v => by
        ext i
        exact real_inner_smul_right (e i) (show TangentSpace (𝓡∂ (n + 1)) x from v) r }

omit [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
theorem frameMap_apply {x : M} (e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x)
    (v : TangentSpace (𝓡∂ (n + 1)) x) (i : Fin (n + 1)) : frameMap e v i = inner ℝ (e i) v := rfl

theorem frameMap_injective {x : M} {e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x}
    (he : Orthonormal ℝ e) : Function.Injective (frameMap e) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := (frameBasis he).sum_repr' (show TangentSpace (𝓡∂ (n + 1)) x from v)
  have h2 : ∀ i, inner ℝ (e i) (show TangentSpace (𝓡∂ (n + 1)) x from v) = 0 := fun i => by
    have h3 := congrArg (fun a : Euc (n + 1) => a i) hv
    exact h3
  simp only [frameBasis_apply, h2, zero_smul, Finset.sum_const_zero] at h1
  exact h1.symm

/-- The coordinates near `x` that belong to the family `e` of tangent vectors at `x`. -/
def coord {x : M} (e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x) (y : M) : Euc (n + 1) :=
  frameMap e (extChartAt (𝓡∂ (n + 1)) x y)

theorem contMDiffAt_coord {x : M} (e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x) {y : M}
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) x).source) (i : Fin (n + 1)) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => coord e z i) y := by
  have h1 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) ∞ (extChartAt (𝓡∂ (n + 1)) x) y :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)
  exact ContMDiffAt.comp (g := fun v : Euc (n + 1) => frameMap e v i) y
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp (frameMap e)).contDiff (n := ∞)).contMDiff.contMDiffAt h1

/-- The derivative at `x` of a linear function of the preferred chart at `x`. -/
theorem mvfderiv_linear_chart (x : M) (ℓ : Euc (n + 1) →L[ℝ] ℝ) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) (fun y => ℓ (extChartAt (𝓡∂ (n + 1)) x y)) x v =
      ℓ (show Euc (n + 1) from v) := by
  have h0 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => ℓ (extChartAt (𝓡∂ (n + 1)) x y)) x :=
    ContMDiffAt.comp (g := fun v : Euc (n + 1) => ℓ v) x
      (ℓ.contDiff (n := ∞)).contMDiff.contMDiffAt (contMDiffAt_extChartAt (n := ∞))
  have h1 := (h0.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have h2 : HasFDerivWithinAt ((fun y => ℓ (extChartAt (𝓡∂ (n + 1)) x y)) ∘
      (extChartAt (𝓡∂ (n + 1)) x).symm) ℓ
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x x) := by
    refine ℓ.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x] with z hz
      simp only [Function.comp_apply, (extChartAt (𝓡∂ (n + 1)) x).right_inv hz]
    · simp only [Function.comp_apply, extChartAt_to_inv]
  have h3 : UniqueDiffWithinAt ℝ (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x x) :=
    (𝓡∂ (n + 1)).uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h4 : (mvfderiv (𝓡∂ (n + 1)) (fun y => ℓ (extChartAt (𝓡∂ (n + 1)) x y)) x :
      Euc (n + 1) →L[ℝ] ℝ) = ℓ := h3.eq h1 h2
  exact congrArg (fun L : Euc (n + 1) →L[ℝ] ℝ => L v) h4

theorem mvfderiv_coord {x : M} (e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) x) (i : Fin (n + 1))
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) (fun y => coord e y i) x v = inner ℝ (e i) v :=
  mvfderiv_linear_chart x ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (frameMap e)) v

/-- The squared distance to `ξ` in given coordinates `ψ`. -/
def sqDist (ψ : M → Euc (n + 1)) (ξ : Euc (n + 1)) (y : M) : ℝ := ∑ i, (ψ y i - ξ i) ^ 2

omit [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
theorem sqDist_nonneg (ψ : M → Euc (n + 1)) (ξ : Euc (n + 1)) (y : M) : 0 ≤ sqDist ψ ξ y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)] in
theorem sqDist_eq (ψ : M → Euc (n + 1)) (ξ : Euc (n + 1)) (y : M) :
    sqDist ψ ξ y = dist (ψ y) ξ ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, sqDist]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]

section Estimates

variable {e : Fin (n + 1) → Field n M} {V : Set M} {ψ : M → Euc (n + 1)}

theorem contMDiffAt_sqDist {y : M}
    (hψ : ∀ i, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y) (ξ : Euc (n + 1)) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (sqDist ψ ξ) y := by
  refine contMDiffAt_finsetSum fun i _ => ?_
  exact ContMDiffAt.comp (g := fun r : ℝ => (r - ξ i) ^ 2) y
    (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (r - ξ i) ^ 2).contMDiff.contMDiffAt (hψ i)

theorem hasDerivAt_sub_sq (r s : ℝ) : HasDerivAt (fun r : ℝ => (r - s) ^ 2) (2 * (r - s)) r := by
  simpa using ((hasDerivAt_id r).sub_const s).fun_pow 2

theorem mvfderiv_sqDist {y : M}
    (hψ : ∀ i, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y) (ξ : Euc (n + 1))
    (v : TangentSpace (𝓡∂ (n + 1)) y) :
    mvfderiv (𝓡∂ (n + 1)) (sqDist ψ ξ) y v =
      ∑ i, 2 * (ψ y i - ξ i) * mvfderiv (𝓡∂ (n + 1)) (fun z => ψ z i) y v := by
  have h1 : ∀ i ∈ Finset.univ, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
      (fun z => (ψ z i - ξ i) ^ 2) y := fun i _ => by
    exact (ContMDiffAt.comp (g := fun r : ℝ => (r - ξ i) ^ 2) y
      (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (r - ξ i) ^ 2).contMDiff.contMDiffAt
      (hψ i)).mdifferentiableAt (by simp)
  refine (mvfderiv_sum h1 v).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [mvfderiv_comp_real (g := fun r : ℝ => (r - ξ i) ^ 2)
    (hasDerivAt_sub_sq _ _).differentiableAt ((hψ i).mdifferentiableAt (by simp)),
    (hasDerivAt_sub_sq _ _).deriv]

theorem hess_sqDist (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y)
    (hψ : ∀ i, ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y) (ξ : Euc (n + 1))
    {y : M} (hy : y ∈ V) (heon : Orthonormal ℝ fun i => e i y)
    (v w : TangentSpace (𝓡∂ (n + 1)) y) :
    hess e (sqDist ψ ξ) y v w = ∑ i, (2 * (mvfderiv (𝓡∂ (n + 1)) (fun z => ψ z i) y v *
      mvfderiv (𝓡∂ (n + 1)) (fun z => ψ z i) y w) +
      2 * (ψ y i - ξ i) * hess e (fun z => ψ z i) y v w) := by
  have h1 : ∀ i ∈ Finset.univ, ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞
      (fun z => (ψ z i - ξ i) ^ 2) y := fun i _ y hy =>
    ContMDiffAt.comp (g := fun r : ℝ => (r - ξ i) ^ 2) y
      (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (r - ξ i) ^ 2).contMDiff.contMDiffAt (hψ i y hy)
  refine (hess_sum hV hesm h1 hy v w).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [hess_comp (g := fun r : ℝ => (r - ξ i) ^ 2) (g' := fun r => 2 * (r - ξ i)) (g'' := 2) hV hesm
    (hψ i) (fun y _ => hasDerivAt_sub_sq _ _) hy heon (by fun_prop) (by
      simpa using ((hasDerivAt_id (ψ y i)).sub_const (ξ i)).const_mul 2)]
  ring

/-- The sum of kernels. -/
def potential (ψ : M → Euc (n + 1)) (t : Finset ℕ) (ξ : ℕ → Euc (n + 1)) (σ : ℕ → ℝ) (b : ℕ)
    (y : M) : ℝ :=
  ∑ k ∈ t, (σ k / (sqDist ψ (ξ k) y + σ k)) ^ b

theorem contMDiffAt_kernel {y : M}
    (hψ : ∀ i, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y) (ξ : Euc (n + 1)) {σ : ℝ}
    (hσ : 0 < σ) (b : ℕ) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => (σ / (sqDist ψ ξ z + σ)) ^ b) y := by
  have h0 : sqDist ψ ξ y + σ ≠ 0 := by have := sqDist_nonneg ψ ξ y; positivity
  have h1 : ContDiffAt ℝ ∞ (fun r : ℝ => (σ / (r + σ)) ^ b) (sqDist ψ ξ y) :=
    (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) h0).pow b
  exact ContMDiffAt.comp (g := fun r : ℝ => (σ / (r + σ)) ^ b) y h1.contMDiffAt
    (contMDiffAt_sqDist hψ ξ)

theorem contMDiffAt_potential {y : M}
    (hψ : ∀ i, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y) {t : Finset ℕ}
    {ξ : ℕ → Euc (n + 1)} {σ : ℕ → ℝ} (hσ : ∀ k ∈ t, 0 < σ k) (b : ℕ) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (potential ψ t ξ σ b) y :=
  contMDiffAt_finsetSum fun k hk => contMDiffAt_kernel hψ (ξ k) (hσ k hk) b

/-- **Adding a potential.**  If the trace of the Hessian of `u` satisfies the estimate with constants
`c` and `C`, and the potential is small at `y`, then the estimate holds for the sum with constants
`c` and `2 C`. -/
theorem hypTrace_add_potential_le (hV : IsOpen V) (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y)
    (hψ : ∀ i, ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y) {u : M → ℝ}
    (hu : ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u y) {t : Finset ℕ} {ξ : ℕ → Euc (n + 1)}
    {σ : ℕ → ℝ} (hσ : ∀ k ∈ t, 0 < σ k) {b : ℕ} (hb : 2 * b + 5 ≤ n) {y : M} (hy : y ∈ V)
    (heon : Orthonormal ℝ fun i => e i y) {ν : Fin (n + 1) → ℝ} (hν : ∑ i, ν i ^ 2 = 1) {c C : ℝ}
    (hC : 0 ≤ C)
    (hA : ∀ k ∈ t, 2 * (n : ℝ) - 1 ≤
      hypTrace ν fun i j => hess e (sqDist ψ (ξ k)) y (e i y) (e j y))
    (hd : ∀ k ∈ t, ∑ i, mvfderiv (𝓡∂ (n + 1)) (sqDist ψ (ξ k)) y (e i y) ^ 2 ≤
      (4 + 4 / (n : ℝ)) * sqDist ψ (ξ k) y)
    (ha : hypTrace ν (fun i j => hess e u y (e i y) (e j y)) ≤
      -c + C * hypSq ν fun i => mvfderiv (𝓡∂ (n + 1)) u y (e i y))
    (hsmall : 16 * C * b * potential ψ t ξ σ b y ≤ 1) :
    hypTrace ν (fun i j => hess e (fun z => u z + potential ψ t ξ σ b z) y (e i y) (e j y)) ≤
      -c + 2 * C * hypSq ν fun i =>
        mvfderiv (𝓡∂ (n + 1)) (fun z => u z + potential ψ t ξ σ b z) y (e i y) := by
  have h0 : ∀ k ∈ t, ∀ z, sqDist ψ (ξ k) z + σ k ≠ 0 := fun k hk z => by
    have := sqDist_nonneg ψ (ξ k) z
    have := hσ k hk
    positivity
  have h1 : ∀ v w, hess e (fun z => u z + potential ψ t ξ σ b z) y v w = hess e u y v w +
      ∑ k ∈ t, (-(b / σ k) * (σ k / (sqDist ψ (ξ k) y + σ k)) ^ (b + 1) *
        hess e (sqDist ψ (ξ k)) y v w + -(b / σ k) * (-((b + 1 : ℕ) / σ k) *
        (σ k / (sqDist ψ (ξ k) y + σ k)) ^ (b + 2)) *
        (mvfderiv (𝓡∂ (n + 1)) (sqDist ψ (ξ k)) y v * mvfderiv (𝓡∂ (n + 1)) (sqDist ψ (ξ k)) y w)) := by
    intro v w
    rw [hess_add hV hesm hu (fun z hz => contMDiffAt_potential (fun i => hψ i z hz) hσ b) hy]
    congr 1
    refine (hess_sum hV hesm (fun k hk z hz =>
      contMDiffAt_kernel (fun i => hψ i z hz) (ξ k) (hσ k hk) b) hy v w).trans ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => -(b / σ k) * (σ k / (r + σ k)) ^ (b + 1))
        (sqDist ψ (ξ k) y) :=
      contDiffAt_const.mul ((contDiffAt_const.div (contDiffAt_id.add contDiffAt_const)
        (h0 k hk y)).pow (b + 1))
    exact hess_comp (g := fun r : ℝ => (σ k / (r + σ k)) ^ b)
      (g' := fun r : ℝ => -(b / σ k) * (σ k / (r + σ k)) ^ (b + 1)) hV hesm
      (fun z hz => contMDiffAt_sqDist (fun i => hψ i z hz) (ξ k))
      (fun z _ => hasDerivAt_kernel (hσ k hk).ne' (h0 k hk z) b) hy heon h2
      ((hasDerivAt_kernel (hσ k hk).ne' (h0 k hk y) (b + 1)).const_mul _) v w
  have h3 : ∀ v, mvfderiv (𝓡∂ (n + 1)) (fun z => u z + potential ψ t ξ σ b z) y v =
      mvfderiv (𝓡∂ (n + 1)) u y v + ∑ k ∈ t, -(b / σ k) *
        (σ k / (sqDist ψ (ξ k) y + σ k)) ^ (b + 1) * mvfderiv (𝓡∂ (n + 1)) (sqDist ψ (ξ k)) y v := by
    intro v
    rw [mvfderiv_fun_add ((hu y hy).mdifferentiableAt (by simp))
      ((contMDiffAt_potential (fun i => hψ i y hy) hσ b).mdifferentiableAt (by simp))]
    change mvfderiv (𝓡∂ (n + 1)) u y v + mvfderiv (𝓡∂ (n + 1)) (potential ψ t ξ σ b) y v = _
    congr 1
    refine (mvfderiv_sum (fun k hk => (contMDiffAt_kernel (fun i => hψ i y hy) (ξ k) (hσ k hk)
      b).mdifferentiableAt (by simp)) v).trans ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have h4 := hasDerivAt_kernel (hσ k hk).ne' (h0 k hk y) b
    rw [mvfderiv_comp_real (g := fun r : ℝ => (σ k / (r + σ k)) ^ b) h4.differentiableAt
      ((contMDiffAt_sqDist (fun i => hψ i y hy) (ξ k)).mdifferentiableAt (by simp)), h4.deriv]
  simp only [h1, h3]
  exact hypTrace_add_kernels_le hb hν (fun k _ => sqDist_nonneg ψ (ξ k) y) hσ hA hd hC ha hsmall

/-- The two bounds for squared distances in coordinates that are orthonormal at `x`. -/
theorem exists_sqDist_bounds (hn : 0 < n) (hV : IsOpen V) {x : M} (hx : x ∈ V)
    (hesm : ∀ i, ∀ y ∈ V, FieldSmoothAt ∞ (e i) y) (heon : ∀ y ∈ V, Orthonormal ℝ fun i => e i y)
    (hψ : ∀ i, ∀ y ∈ V, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun z => ψ z i) y)
    (hψx : ∀ i j, mvfderiv (𝓡∂ (n + 1)) (fun z => ψ z i) x (e j x) = if i = j then 1 else 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ y in 𝓝 x, ∀ ξ : Euc (n + 1), (∀ i, |ψ y i - ξ i| < ρ) →
      (∀ ν : Fin (n + 1) → ℝ, ∑ i, ν i ^ 2 = 1 → 2 * (n : ℝ) - 1 ≤
        hypTrace ν fun i j => hess e (sqDist ψ ξ) y (e i y) (e j y)) ∧
      ∑ i, mvfderiv (𝓡∂ (n + 1)) (sqDist ψ ξ) y (e i y) ^ 2 ≤
        (4 + 4 / (n : ℝ)) * sqDist ψ ξ y := by
  obtain ⟨ρ, hρ, h⟩ := exists_quadratic_bounds (x := x) hn
    (J := fun y i j => mvfderiv (𝓡∂ (n + 1)) (fun z => ψ z i) y (e j y))
    (H := fun y i j k => hess e (fun z => ψ z i) y (e j y) (e k y))
    (fun i j => (ContMDiffAt.mvfderiv (hψ i x hx) (hesm j x hx) (m := ∞) (by simp)).continuousAt)
    (fun i j k => (contMDiffAt_nabla_inner hV (hesm j) (hesm k)
      (fun y hy => fieldSmoothAt_gradField (fun i => hesm i y hy) (hψ i y hy)) hx).continuousAt)
    hψx
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h, hV.mem_nhds hx] with y hy hyV ξ hξ
  obtain ⟨h1, h2⟩ := hy (fun i => ψ y i - ξ i) hξ
  constructor
  · intro ν hν
    refine (h1 ν hν).trans (le_of_eq ?_)
    simp only [hypTrace, hess_sqDist hV hesm hψ ξ hyV (heon y hyV)]
  · refine (le_of_eq ?_).trans h2
    exact Finset.sum_congr rfl fun j _ => by rw [mvfderiv_sqDist (fun i => hψ i y hyV)]

end Estimates

end FreeBoundaryYau
