-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Cutoff
public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Regular

/-!
# White's strict maximum principle

A stationary set cannot touch from inside a region whose boundary is strictly mean convex at the
contact point.  The proof tests stationarity with one field `X = h Z`, where `Z` is the gradient of
a function `w` that has a strict minimum over the set at the contact point, and `h` is a decreasing
function of `w` that vanishes away from this point.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Module
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

variable {n : ℕ} [NeZero n] {M : Type*} [EMetricSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

/-- The pointwise estimate.  If `dh = κ ⟨Z, ·⟩` with `κ ≤ -C h` and the trace of `∇ Z` over the
tangent plane is at most `-c + C |Z^T|²`, then the divergence of `h Z` along `S` is at most
`-c h`. -/
theorem divAlong_le {S : Set M} {y : M} (hy : y ∈ regInterior n S)
    {e : Fin (n + 1) → Field n M} (he : Orthonormal ℝ fun i => e i y) {h : M → ℝ} {Z : Field n M}
    (hh : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ h y) (hZ : FieldSmoothAt ∞ Z y) {c C κ : ℝ}
    (hh0 : 0 ≤ h y)
    (hdh : ∀ v, mvfderiv (𝓡∂ (n + 1)) h y v = κ * inner ℝ (Z y) v) (hκ : κ ≤ -C * h y)
    (hbound : ∀ ν : Fin (n + 1) → ℝ, ∑ i, ν i ^ 2 = 1 →
      ∑ i, inner ℝ (nabla Z y (e i y)) (e i y)
        - ∑ i, ∑ j, ν i * ν j * inner ℝ (nabla Z y (e i y)) (e j y) ≤
        -c + C * (∑ i, inner ℝ (Z y) (e i y) ^ 2 - (∑ i, inner ℝ (Z y) (e i y) * ν i) ^ 2)) :
    divAlong (fun z => h z • Z z) y (tangentPlane n S y) ≤ -c * h y := by
  obtain ⟨hyS, -, W, ν, hW, hyW, hν, -⟩ := id hy
  have hν1 : ‖ν y‖ = 1 := hν.norm_eq y ⟨hyS, hyW⟩
  have hνQ := hν.normal y ⟨hyS, hyW⟩
  rw [divAlong_eq he hν1 hνQ (finrank_tangentPlane hy)]
  simp only [nabla_smul hh hZ, hdh]
  -- coordinates of the unit normal
  have hsq : ∀ v : TangentSpace (𝓡∂ (n + 1)) y, ∑ i, inner ℝ (e i y) v ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have h1 := (frameBasis he).sum_sq_norm_inner_right v
    simpa [frameBasis_apply, sq_abs] using h1
  have hνcoord : ∑ i, inner ℝ (e i y) (ν y) ^ 2 = 1 := by rw [hsq, hν1, one_pow]
  have hZν : ∑ i, inner ℝ (Z y) (e i y) * inner ℝ (e i y) (ν y) = inner ℝ (Z y) (ν y) := by
    have h1 := (frameBasis he).sum_inner_mul_inner (Z y) (ν y)
    simpa [frameBasis_apply] using h1
  have hquad : inner ℝ (nabla Z y (ν y)) (ν y) = ∑ i, ∑ j, inner ℝ (e i y) (ν y) *
      inner ℝ (e j y) (ν y) * inner ℝ (nabla Z y (e i y)) (e j y) := by
    have h1 := inner_map_self_eq_sum (nablaL Z y) (frameBasis he) (ν y)
    simpa [frameBasis_apply, nablaL_apply] using h1
  have hb := hbound (fun i => inner ℝ (e i y) (ν y)) hνcoord
  rw [hZν, ← hquad] at hb
  have hG : 0 ≤ ∑ i, inner ℝ (Z y) (e i y) ^ 2 - inner ℝ (Z y) (ν y) ^ 2 := by
    have h1 : ∑ i, inner ℝ (Z y) (e i y) ^ 2 = ‖Z y‖ ^ 2 := by
      rw [← hsq]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    have h2 := abs_real_inner_le_norm (Z y) (ν y)
    rw [hν1, mul_one] at h2
    have h3 : inner ℝ (Z y) (ν y) ^ 2 ≤ ‖Z y‖ ^ 2 := by
      rw [← sq_abs (inner ℝ (Z y) (ν y))]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  set G := ∑ i, inner ℝ (Z y) (e i y) ^ 2 - inner ℝ (Z y) (ν y) ^ 2 with hGdef
  set F := ∑ i, inner ℝ (nabla Z y (e i y)) (e i y) - inner ℝ (nabla Z y (ν y)) (ν y) with hFdef
  have hexp : ∑ i, inner ℝ (h y • nabla Z y (e i y) + (κ * inner ℝ (Z y) (e i y)) • Z y) (e i y)
      - inner ℝ (h y • nabla Z y (ν y) + (κ * inner ℝ (Z y) (ν y)) • Z y) (ν y)
      = h y * F + κ * G := by
    simp only [inner_add_left, inner_smul_left, Finset.sum_add_distrib, hFdef, hGdef, mul_sub,
      Finset.mul_sum, RCLike.conj_to_real]
    have h1 : ∀ i, κ * inner ℝ (Z y) (e i y) * inner ℝ (Z y) (e i y)
        = κ * inner ℝ (Z y) (e i y) ^ 2 := fun i => by ring
    simp only [h1]
    ring
  rw [hexp]
  have h1 : h y * F ≤ h y * (-c + C * G) := mul_le_mul_of_nonneg_left hb hh0
  have h2 : κ * G ≤ -C * h y * G := mul_le_mul_of_nonneg_right hκ hG
  linarith [h1, h2]

/-- The divergence of a smooth field along the regular interior is continuous. -/
theorem continuousWithinAt_divAlong {S V : Set M} (hV : IsOpen V) {X : Field n M}
    (hX : ∀ y ∈ V, FieldSmoothAt ∞ X y) (hreg : S ∩ V ∩ reg n S ⊆ regInterior n S) {y : M}
    (hy : y ∈ reg n S) (hyV : y ∈ V) :
    ContinuousWithinAt (fun z => divAlong X z (tangentPlane n S z)) (reg n S) y := by
  have hregS : reg n S ⊆ S := by
    rintro z (hz | hz)
    exacts [hz.1, hz.1]
  obtain ⟨hyS, -, W, ν, hW, hyW, hν, -⟩ := hreg ⟨⟨hregS hy, hyV⟩, hy⟩
  obtain ⟨U, e, hU, hyU, hesm, heon⟩ := exists_orthonormal_frame (n := n) y
  have hO : IsOpen (V ∩ W ∩ U) := (hV.inter hW).inter hU
  have hyO : y ∈ V ∩ W ∩ U := ⟨⟨hyV, hyW⟩, hyU⟩
  have hcont : ContinuousAt (fun z => ∑ i, inner ℝ (nabla X z (e i z)) (e i z)
      - inner ℝ (nabla X z (ν z)) (ν z)) y := by
    have hXO : ∀ z ∈ V ∩ W ∩ U, FieldSmoothAt ∞ X z := fun z hz => hX z hz.1.1
    have hνO : ∀ z ∈ V ∩ W ∩ U, FieldSmoothAt ∞ ν z := fun z hz => hν.smooth.at hW hz.1.2
    have heO : ∀ i, ∀ z ∈ V ∩ W ∩ U, FieldSmoothAt ∞ (e i) z := fun i z hz => hesm i z hz.2
    refine ContinuousAt.sub (tendsto_finsetSum _ fun i _ => ?_) ?_
    · exact (contMDiffAt_nabla_inner hO (heO i) (heO i) hXO hyO).continuousAt
    · exact (contMDiffAt_nabla_inner hO hνO hνO hXO hyO).continuousAt
  refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO)] with z hz hzO
    have hzS := hregS hz
    exact divAlong_eq (heon z hzO.2) (hν.norm_eq z ⟨hzS, hzO.1.2⟩) (hν.normal z ⟨hzS, hzO.1.2⟩)
      (finrank_tangentPlane (hreg ⟨⟨hzS, hzO.1.1⟩, hz⟩))
  · exact divAlong_eq (heon y hyU) (hν.norm_eq y ⟨hyS, hyW⟩) (hν.normal y ⟨hyS, hyW⟩)
      (finrank_tangentPlane (hreg ⟨⟨hyS, hyV⟩, hy⟩))

/-- A bound for the divergence along the regular interior by the coefficients of `∇ X`. -/
theorem abs_divAlong_le {S : Set M} {X : Field n M} {y : M} (hy : y ∈ regInterior n S)
    {e : Fin (n + 1) → TangentSpace (𝓡∂ (n + 1)) y} (he : Orthonormal ℝ e) :
    |divAlong X y (tangentPlane n S y)| ≤
      2 * ∑ i, ∑ j, |inner ℝ (nabla X y (e i)) (e j)| := by
  obtain ⟨hyS, -, W, ν, hW, hyW, hν, -⟩ := id hy
  have hν1 : ‖ν y‖ = 1 := hν.norm_eq y ⟨hyS, hyW⟩
  rw [divAlong_eq he hν1 (hν.normal y ⟨hyS, hyW⟩) (finrank_tangentPlane hy)]
  have hquad : inner ℝ (nabla X y (ν y)) (ν y) = ∑ i, ∑ j, inner ℝ (e i) (ν y) *
      inner ℝ (e j) (ν y) * inner ℝ (nabla X y (e i)) (e j) := by
    have h1 := inner_map_self_eq_sum (nablaL X y) (frameBasis he) (ν y)
    simpa [frameBasis_apply, nablaL_apply] using h1
  have hcoord : ∀ i, |inner ℝ (e i) (ν y)| ≤ 1 := by
    intro i
    have h1 := abs_real_inner_le_norm (e i) (ν y)
    rwa [he.1 i, hν1, mul_one] at h1
  have h1 : |∑ i, inner ℝ (nabla X y (e i)) (e i)| ≤
      ∑ i, ∑ j, |inner ℝ (nabla X y (e i)) (e j)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.single_le_sum (f := fun j => |inner ℝ (nabla X y (e i)) (e j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : |inner ℝ (nabla X y (ν y)) (ν y)| ≤
      ∑ i, ∑ j, |inner ℝ (nabla X y (e i)) (e j)| := by
    rw [hquad]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    calc |inner ℝ (e i) (ν y)| * |inner ℝ (e j) (ν y)| * |inner ℝ (nabla X y (e i)) (e j)|
        ≤ 1 * 1 * |inner ℝ (nabla X y (e i)) (e j)| := by
          gcongr
          exacts [hcoord i, hcoord j]
      _ = _ := by ring
  exact (abs_sub _ _).trans (by linarith)

end FreeBoundaryYau
