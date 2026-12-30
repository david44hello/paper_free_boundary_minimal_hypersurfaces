-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.SideOfSheet
public import FreeBoundaryYau.Contact
public import FreeBoundaryYau.Connection

/-!
# The positive side of a hypersurface in a chart

A sign `s` in the preferred chart at `x` that changes exactly across `S` selects one of the two unit normals of `S` at a regular
point: the normal that points to the side `s = 1`.  At a point of the boundary of the manifold only the direction into the
manifold counts.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The open half ball of radius `r` in the preferred chart at `x`. -/
def halfBall (x : M) (r : ℝ) : Set (Euc (n + 1)) :=
  ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ {z | 0 < z 0}

/-- In the half ball of radius `r` the sign `s` is constant near the points outside `S`, and it changes across `S` at the points
outside `A`. -/
structure IsChartSign (S A : Set M) (x : M) (r : ℝ) (s : Euc (n + 1) → ℤˣ) : Prop where
  pos : 0 < r
  subset : ball (extChartAt (𝓡∂ (n + 1)) x x) r ∩ {z | 0 ≤ z 0} ⊆ (extChartAt (𝓡∂ (n + 1)) x).target
  const : ∀ z ∈ halfBall x r \ chartSet x A, z ∉ chartSet x S → ∀ᶠ w in 𝓝 z, s w = s z
  change : ∀ z ∈ halfBall x r \ chartSet x A, z ∈ chartSet x S → ∀ Q P R, IsBox (chartSet x S) Q P R → z ∈ Q →
    ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ chartSet x S → s w = ε * boxSign P w

/-- In the directions near `v` from `q` the sign `s` has the value `ε`. -/
def Points (x : M) (s : Euc (n + 1) → ℤˣ) (q : M) (v : TangentSpace (𝓡∂ (n + 1)) q) (ε : ℤˣ) : Prop :=
  ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (chartVec x q v), s (extChartAt (𝓡∂ (n + 1)) x q + p.1 • p.2) = ε

/-- The direction `v` from `q` leads into the interior of the manifold. -/
def Inside (x q : M) (v : TangentSpace (𝓡∂ (n + 1)) q) : Prop :=
  0 < (extChartAt (𝓡∂ (n + 1)) x q) 0 ∨ 0 < (chartVec x q v) 0

/-- The vector `v` at `q` points to the side `s = 1`, and `-v` to the side `s = -1`, as far as these directions
lead into the manifold. -/
def IsPositiveSide (x : M) (s : Euc (n + 1) → ℤˣ) (q : M) (v : TangentSpace (𝓡∂ (n + 1)) q) : Prop :=
  (Inside x q v → Points x s q v 1) ∧ (Inside x q (-v) → Points x s q (-v) (-1))

theorem IsPositiveSide.not_neg {x : M} {s : Euc (n + 1) → ℤˣ} {q : M} {v : TangentSpace (𝓡∂ (n + 1)) q}
    (h : IsPositiveSide x s q v) (h' : IsPositiveSide x s q (-v)) (hin : Inside x q v ∨ Inside x q (-v)) : False := by
  have key : ∀ w : TangentSpace (𝓡∂ (n + 1)) q, Points x s q w 1 → Points x s q w (-1) → False := by
    intro w h1 h2
    obtain ⟨t, h3, h4⟩ := (h1.and h2).exists
    rw [h3] at h4
    exact absurd h4 (by decide)
  rcases hin with hin | hin
  · exact key v (h.1 hin) (by
      have h1 := h'.2
      rw [neg_neg] at h1
      exact h1 hin)
  · exact key (-v) (h'.1 hin) (h.2 hin)

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- Where an interior sheet touches the boundary of the manifold, its tangent plane is tangent to the boundary. -/
theorem IsInteriorSheet.chartVec_zero {S : Set M} {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (h : IsInteriorSheet n S q) (hq0 : (extChartAt (𝓡∂ (n + 1)) x q) 0 = 0) {v : TangentSpace (𝓡∂ (n + 1)) q}
    (hv : v ∈ tangentPlane n S q) : (chartVec x q v) 0 = 0 := by
  obtain ⟨G, hG⟩ := h.exists_param hq
  have hnonneg : ∀ᶠ y in 𝓝 (0 : Euc n), 0 ≤ (G y) 0 := by
    filter_upwards [hG.mem] with y hy
    have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x hy.1
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  have hd : HasFDerivAt (fun y => (G y) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp (fderiv ℝ G 0)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp 0
      (hG.contDiff.differentiableAt (by simp)).hasFDerivAt
  have hmin : IsLocalMin (fun y => (G y) 0) 0 := by
    filter_upwards [hnonneg] with y hy
    simp only [hG.zero, hq0]
    exact hy
  have h0 := hmin.hasFDerivAt_eq_zero hd
  have h1 := hG.tangent.self_of_nhds
  have h2 : chartInv x (G 0) = q := by
    rw [hG.zero]
    exact (extChartAt (𝓡∂ (n + 1)) x).left_inv hq
  rw [h2] at h1
  obtain ⟨w, hw⟩ := h1 v hv
  rw [← hw]
  exact congrArg (fun T => T w) h0

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- A linear function in the chart that vanishes on the tangent plane is determined by its value on the unit normal. -/
theorem chart_functional_eq {S : Set M} {x q : M} (h : q ∈ regInterior n S) {v : TangentSpace (𝓡∂ (n + 1)) q}
    (hv : ‖v‖ = 1) (hperp : ∀ w ∈ tangentPlane n S q, inner ℝ v w = 0) (l : Euc (n + 1) →L[ℝ] ℝ)
    (hl : ∀ w ∈ tangentPlane n S q, l (chartVec x q w) = 0) (w : TangentSpace (𝓡∂ (n + 1)) q) :
    l (chartVec x q w) = inner ℝ v w * l (chartVec x q v) := by
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
  have h1 : finrank ℝ (TangentSpace (𝓡∂ (n + 1)) q) = n + 1 := finrank_tangentSpace q
  have h2 : finrank ℝ (tangentPlane n S q) = n := finrank_tangentPlane h
  exact functional_eq_inner_mul (V := TangentSpace (𝓡∂ (n + 1)) q) (m := n) (P := tangentPlane n S q) h1 h2 (ν := v)
    hv hperp (l := fun w => l (chartVec x q w)) (fun a b => by rw [chartVec_add, map_add])
    (fun a b => by rw [chartVec_smul, map_smul, smul_eq_mul]) hl w

/-- One of the two unit normals at a point of the regular interior leads into the manifold. -/
theorem inside_or_inside_neg {S : Set M} {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (h : q ∈ regInterior n S) {v : TangentSpace (𝓡∂ (n + 1)) q} (hv : ‖v‖ = 1)
    (hperp : ∀ w ∈ tangentPlane n S q, inner ℝ v w = 0) : Inside x q v ∨ Inside x q (-v) := by
  have hnn : 0 ≤ (extChartAt (𝓡∂ (n + 1)) x q) 0 := by
    have h1 := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x ((extChartAt (𝓡∂ (n + 1)) x).map_source hq)
    rw [range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  rcases hnn.lt_or_eq with h0 | h0
  · exact Or.inl (Or.inl h0)
  have h1 : (chartVec x q v) 0 ≠ 0 := by
    intro h1
    obtain ⟨w, hw⟩ := (chartVec_bijective hq).2 (EuclideanSpace.single 0 1)
    have h2 := chart_functional_eq h hv hperp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))
      (fun a ha => h.2.1.chartVec_zero hq h0.symm ha) w
    have h3 : (chartVec x q w) 0 = inner ℝ v w * (chartVec x q v) 0 := h2
    rw [hw, h1, mul_zero] at h3
    simp at h3
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · refine Or.inr (Or.inr ?_)
    rw [chartVec_neg]
    change 0 < -(chartVec x q v) 0
    linarith
  · exact Or.inl (Or.inr h2)

/-- The field `ν` is on the open set `V` a continuous unit normal of `S` that points to the side `s = 1`.  At the points of the
boundary of the manifold that are limits of other points of `S` nothing is asked about the side. -/
structure IsOriented [NeZero n] (S : Set M) (x : M) (s : Euc (n + 1) → ℤˣ) (V : Set M) (ν : Field n M) : Prop where
  isOpen : IsOpen V
  source : V ⊆ (extChartAt (𝓡∂ (n + 1)) x).source
  reg : S ∩ V ⊆ reg n S
  cont : ∀ q ∈ S ∩ V, ContinuousAt (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q
  norm_eq : ∀ q ∈ S ∩ V, ‖ν q‖ = 1
  normal : ∀ q ∈ S ∩ V, ∀ v ∈ tangentPlane n S q, inner ℝ (ν q) v = 0
  side : ∀ q ∈ S ∩ V, (q ∉ (𝓡∂ (n + 1)).boundary M ∨ q ∉ closure (S \ (𝓡∂ (n + 1)).boundary M)) →
    IsPositiveSide x s q (ν q)

end FreeBoundaryYau
