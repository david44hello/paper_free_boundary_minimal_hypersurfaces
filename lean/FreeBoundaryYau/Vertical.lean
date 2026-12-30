-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Contact

/-!
# The vertical divergence identity

The identity for the divergence of a vertical field `F(s) ∂_s` along a hyperplane, which the first
variation estimates on the warped ends in Section 4 use.
-/

@[expose] public section

open Set Filter Topology Bundle Manifold Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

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
  obtain ⟨W, e, -, hxW, -, heon⟩ := exists_orthonormal_frame (n := n) x
  have he := heon x hxW
  have hUx : ‖U x‖ = 1 := hU1.self_of_nhds
  set α : ℝ := √(1 - z ^ 2) with hα
  have hα2 : α ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  set ν : TangentSpace (𝓡∂ (n + 1)) x := α • U x + z • v with hνdef
  have hUU : inner ℝ (U x) (U x) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hUx, one_pow]
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvU' : inner ℝ v (U x) = (0 : ℝ) := by rw [real_inner_comm, hvU]
  have hν1 : ‖ν‖ = 1 := by
    have h1 : ‖ν‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hνdef]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hUU, hvv, hvU,
        hvU', RCLike.conj_to_real]
      linear_combination hα2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hFs : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y => F (s y)) x :=
    ContMDiffAt.comp (g := F) x hF.contMDiffAt hs
  have hdF : ∀ w, mvfderiv (𝓡∂ (n + 1)) (fun y => F (s y)) x w =
      deriv F (s x) * mvfderiv (𝓡∂ (n + 1)) s x w := fun w =>
    mvfderiv_comp_real (hF.differentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) w
  rw [divAlong_eq he hν1 hν hT, divAlong_top he]
  simp only [nabla_smul hFs hU, hdF, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the trace of the second term
  have h1 : ∑ i, deriv F (s x) * mvfderiv (𝓡∂ (n + 1)) s x (e i x) * inner ℝ (U x) (e i x) =
      deriv F (s x) := by
    have h2 := (frameBasis he).sum_repr' (U x)
    simp only [frameBasis_apply] at h2
    have h3 : ∑ i, inner ℝ (e i x) (U x) * mvfderiv (𝓡∂ (n + 1)) s x (e i x) = 1 := by
      rw [← hsU]
      conv_rhs => rw [← h2]
      simp only [map_sum, map_smul, smul_eq_mul]
    calc _ = deriv F (s x) * ∑ i, inner ℝ (e i x) (U x) * mvfderiv (𝓡∂ (n + 1)) s x (e i x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]; ring
      _ = _ := by rw [h3, mul_one]
  rw [h1]
  -- the normal part
  have h4 : nabla U x ν = α • nabla U x (U x) + z • nabla U x v := by
    simp only [← nablaL_apply, hνdef, map_add, map_smul]
  have h5 : ∀ w, inner ℝ (nabla U x w) (U x) = 0 := inner_nabla_self hU hU1
  have h6 : inner ℝ (nabla U x ν) ν = α * z * inner ℝ (nabla U x (U x)) v
      + z ^ 2 * inner ℝ (nabla U x v) v := by
    rw [h4, hνdef]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h5,
      RCLike.conj_to_real]
    ring
  have h7 : mvfderiv (𝓡∂ (n + 1)) s x ν = α + z * mvfderiv (𝓡∂ (n + 1)) s x v := by
    rw [hνdef, map_add, map_smul, map_smul, hsU]
    simp
  have h8 : inner ℝ (U x) ν = α := by
    rw [hνdef, inner_add_right, inner_smul_right, inner_smul_right, hUU, hvU]
    ring
  rw [h6, h7, h8]
  linear_combination -(deriv F (s x)) * hα2

end FreeBoundaryYau
