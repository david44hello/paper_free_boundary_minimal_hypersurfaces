-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Parity
public import FreeBoundaryYau.DiskAvoidance
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Crossing parity in a convex set with a small singular set

An open convex set of dimension `n + 1` without a relatively closed set of `(n - 1)`-dimensional measure zero has
the crossing parity of `exists_parity`.  The simply connected dense part is the star of a point: the set of
the points that the point sees past the singular set.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace FreeBoundaryYau

section Star

variable {n : ℕ} {C Z : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The points `y` such that the segment from `p` to `y` lies in `C` and does not meet `Z`. -/
def starPart (C Z : Set (EuclideanSpace ℝ (Fin (n + 1)))) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) := {y | ∀ t ∈ Icc (0 : ℝ) 1, p + t • (y - p) ∈ C \ Z}

theorem starPart_subset (p : EuclideanSpace ℝ (Fin (n + 1))) : starPart C Z p ⊆ C \ Z := fun y hy => by
  have h := hy 1 (by simp)
  rwa [one_smul, add_sub_cancel] at h

theorem isOpen_starPart (hCZ : IsOpen (C \ Z)) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    IsOpen (starPart C Z p) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => p + q.2 • (q.1 - p) := by fun_prop
  exact h1.continuousAt.eventually (hCZ.mem_nhds (hy t ht))

theorem starConvex_starPart (p : EuclideanSpace ℝ (Fin (n + 1))) : StarConvex ℝ p (starPart C Z p) := by
  intro y hy a b ha hb hab t ht
  have h1 : p + t • (a • p + b • y - p) = p + (t * b) • (y - p) := by
    have h2 : a = 1 - b := by linarith
    rw [h2]
    module
  rw [h1]
  exact hy _ ⟨mul_nonneg ht.1 hb, mul_le_one₀ ht.2 hb (by linarith)⟩

/-- In an open convex subset of `C` the star of `p` is dense and connected. -/
theorem starPart_inter (hn : 1 ≤ n) (hC : Convex ℝ C) (hZ : μH[(n : ℝ) - 1] Z = 0)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ C \ Z) {B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB : Convex ℝ B) (hBo : IsOpen B) (hBC : B ⊆ C) (hBne : B.Nonempty) :
    (B ∩ starPart C Z p).Nonempty ∧ IsPreconnected (B ∩ starPart C Z p) := by
  let bad : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun v =>
    {w | ∃ z ∈ Z, ∃ a b : ℝ, w = p + a • v + b • (z - p)}
  have hbad : ∀ v, volume (bad v) = 0 := fun v => volume_cone_zero hn hZ p v
  have hpos : 0 < volume B := hBo.measure_pos volume hBne
  have hconvC : ∀ y ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, p + t • (y - p) ∈ C := fun y hy t ht =>
    hC.add_smul_sub_mem hp.1 hy ht
  constructor
  · obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, w ∉ bad 0 := by
      by_contra h
      push Not at h
      exact hpos.ne' (measure_mono_null h (hbad 0))
    refine ⟨w, hwB, fun t ht => ⟨hconvC w (hBC hwB) t ht, fun hz => ?_⟩⟩
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_smul, add_zero] at hz
      exact hp.2 hz
    · refine hw ⟨_, hz, 0, t⁻¹, ?_⟩
      rw [smul_zero, add_zero, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul,
        add_sub_cancel]
  · refine isPreconnected_of_forall_pair fun y₁ hy₁ y₂ hy₂ => ?_
    obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, w ∉ bad (y₁ - p) ∪ bad (y₂ - p) := by
      by_contra h
      push Not at h
      exact hpos.ne' (measure_mono_null h (measure_union_null (hbad _) (hbad _)))
    have hseg : ∀ y ∈ B ∩ starPart C Z p, w ∉ bad (y - p) → segment ℝ y w ⊆ B ∩ starPart C Z p := by
      intro y hy hwy q hq
      have hqB := hB.segment_subset hy.1 hwB hq
      refine ⟨hqB, fun t ht => ⟨hconvC q (hBC hqB) t ht, fun hz => ?_⟩⟩
      rw [segment_eq_image'] at hq
      obtain ⟨σ, hσ, rfl⟩ := hq
      beta_reduce at hz hqB
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [zero_smul, add_zero] at hz
        exact hp.2 hz
      rcases eq_or_ne σ 0 with rfl | hσ0
      · rw [zero_smul, add_zero] at hz
        exact (hy.2 t ht).2 hz
      refine hwy ⟨_, hz, -((1 - σ) / σ), (t * σ)⁻¹, ?_⟩
      have h1 : (t * σ)⁻¹ * t = σ⁻¹ := by field_simp
      have h2 : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ0
      have h3 : (1 - σ) / σ = σ⁻¹ - 1 := by field_simp
      rw [add_sub_cancel_left, smul_smul, h1, h3]
      have h4 : σ⁻¹ • (y + σ • (w - y) - p) = σ⁻¹ • (y - p) + (w - y) := by
        rw [show y + σ • (w - y) - p = (y - p) + σ • (w - y) by abel, smul_add, smul_smul, h2, one_smul]
      rw [h4]
      module
    refine ⟨segment ℝ y₁ w ∪ segment ℝ y₂ w, union_subset
      (hseg y₁ hy₁ fun h => hw (Or.inl h)) (hseg y₂ hy₂ fun h => hw (Or.inr h)),
      Or.inl (left_mem_segment ℝ y₁ w), Or.inr (left_mem_segment ℝ y₂ w), ?_⟩
    exact IsPreconnected.union w (right_mem_segment ℝ y₁ w) (right_mem_segment ℝ y₂ w)
      (convex_segment y₁ w).isPreconnected (convex_segment y₂ w).isPreconnected

/-- **Crossing parity in a convex set.**  Let `C` be open and convex, let `Z` have `(n - 1)`-dimensional measure zero
and be closed in `C`, and let `T` divide small neighborhoods of each of its points in `C` outside `Z` into two
connected sides.  Then there is a sign on `C` that is constant near each point outside `T` and `Z`, and that
changes across `T` at each point outside `Z`. -/
theorem exists_parity_convex (hn : 1 ≤ n) (hC : Convex ℝ C) (hCne : C.Nonempty) (hCo : IsOpen C)
    (hZ : μH[(n : ℝ) - 1] Z = 0) (hCZ : IsOpen (C \ Z)) {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hT : IsOpen ((C \ Z) \ T))
    (hbox : ∀ z ∈ C \ Z, z ∈ T → ∀ N ∈ 𝓝 z, ∃ Q P R, IsBox T Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧
      z ∈ Q ∧ Q ⊆ N) :
    ∃ s : EuclideanSpace ℝ (Fin (n + 1)) → ℤˣ, (∀ z ∈ C \ Z, z ∉ T → ∀ᶠ w in 𝓝 z, s w = s z) ∧
      ∀ z ∈ C \ Z, z ∈ T → ∀ Q P R, IsBox T Q P R → z ∈ Q →
        ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ T → s w = ε * boxSign P w := by
  classical
  -- a point outside `Z`
  obtain ⟨p, hp⟩ : (C \ Z).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have h1 : volume C = 0 := by
      refine measure_mono_null ?_ (volume_cone_zero hn hZ 0 0)
      intro w hw
      exact ⟨w, h hw, 0, 1, by simp⟩
    exact (hCo.measure_pos volume hCne).ne' h1
  let Y := (C \ Z : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let A := starPart C Z p
  have hpA : p ∈ A := fun t _ => by rw [sub_self, smul_zero, add_zero]; exact hp
  have : ContractibleSpace A := (starConvex_starPart p).contractibleSpace ⟨p, hpA⟩
  have : LocallyPathConnectedSpace A := (isOpen_starPart hCZ p).locallyPathConnectedSpace
  let φ : C(A, Y) := ⟨fun a => ⟨a.1, starPart_subset p a.2⟩, by fun_prop⟩
  have hYe : IsOpenEmbedding (Subtype.val : Y → EuclideanSpace ℝ (Fin (n + 1))) :=
    hCZ.isOpenEmbedding_subtypeVal
  have hφ : ∀ y : Y, ∀ N ∈ 𝓝 y, ∃ B ∈ 𝓝 y, B ⊆ N ∧ (φ ⁻¹' B).Nonempty ∧ IsPreconnected (φ ⁻¹' B) := by
    intro y N hN
    rw [hYe.isInducing.nhds_eq_comap, mem_comap] at hN
    obtain ⟨N', hN', hsub⟩ := hN
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN' (hCo.mem_nhds y.2.1))
    refine ⟨Subtype.val ⁻¹' ball (y : EuclideanSpace ℝ (Fin (n + 1))) r,
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr),
      fun w hw => hsub (hball hw).1, ?_⟩
    obtain ⟨⟨a, haB, haA⟩, hconn⟩ := starPart_inter hn hC hZ hp (convex_ball (y : EuclideanSpace ℝ (Fin (n + 1))) r)
      isOpen_ball (fun w hw => (hball hw).2) ⟨y, mem_ball_self hr⟩
    refine ⟨⟨⟨a, haA⟩, haB⟩, ?_⟩
    rw [← (IsInducing.subtypeVal (t := A)).isPreconnected_image]
    convert hconn using 1
    ext w
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact ⟨ha', a'.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨w, h2⟩, h1, rfl⟩
  -- boxes in the subspace
  have hsubBox : ∀ Q P R, IsBox T Q P R → IsBox (Subtype.val ⁻¹' T : Set Y) (Subtype.val ⁻¹' Q)
      (Subtype.val ⁻¹' P) (Subtype.val ⁻¹' R) := by
    intro Q P R h
    have hcl := fun D : Set (EuclideanSpace ℝ (Fin (n + 1))) =>
      hYe.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtype_val D
    exact
      { isOpen := h.isOpen.preimage continuous_subtype_val
        isOpen_left := h.isOpen_left.preimage continuous_subtype_val
        isOpen_right := h.isOpen_right.preimage continuous_subtype_val
        disjoint := h.disjoint.preimage _
        union := by rw [← preimage_union, h.union, preimage_sdiff]
        mem_left := fun z hz => by rw [← hcl]; exact h.mem_left z hz
        mem_right := fun z hz => by rw [← hcl]; exact h.mem_right z hz }
  have hTc : IsClosed (Subtype.val ⁻¹' T : Set Y) := by
    rw [← isOpen_compl_iff]
    have h1 : (Subtype.val ⁻¹' T : Set Y)ᶜ = Subtype.val ⁻¹' ((C \ Z) \ T) := by
      ext w
      exact ⟨fun h => ⟨w.2, h⟩, fun h => h.2⟩
    rw [h1]
    exact hT.preimage continuous_subtype_val
  obtain ⟨s, hs1, hs2⟩ := exists_parity hTc (fun z hz N hN => by
    rw [hYe.isInducing.nhds_eq_comap, mem_comap] at hN
    obtain ⟨N', hN', hsub⟩ := hN
    obtain ⟨Q, P, R, h, hP, hR, hzQ, hQN⟩ := hbox z z.2 hz (N' ∩ (C \ Z)) (inter_mem hN' (hCZ.mem_nhds z.2))
    have hconn : ∀ D ⊆ Q, IsPreconnected D → IsPreconnected (Subtype.val ⁻¹' D : Set Y) := by
      intro D hDQ hD
      rw [← (IsInducing.subtypeVal (t := C \ Z)).isPreconnected_image,
        Subtype.image_preimage_coe, inter_eq_right.2 fun w hw => (hQN (hDQ hw)).2]
      exact hD
    have hPQ : P ⊆ Q := fun w hw => ((h.union ▸ (Or.inl hw : w ∈ P ∪ R)) : w ∈ Q \ T).1
    have hRQ : R ⊆ Q := fun w hw => ((h.union ▸ (Or.inr hw : w ∈ P ∪ R)) : w ∈ Q \ T).1
    exact ⟨_, _, _, hsubBox Q P R h, hconn P hPQ hP, hconn R hRQ hR, hzQ,
      fun w hw => hsub (hQN hw).1⟩) φ hφ
  let s' : EuclideanSpace ℝ (Fin (n + 1)) → ℤˣ := fun w => if h : w ∈ C \ Z then s ⟨w, h⟩ else 1
  have hs' : ∀ y : Y, s' y = s y := fun y => dif_pos y.2
  refine ⟨s', fun z hz hzT => ?_, fun z hz hzT Q P R h hzQ => ?_⟩
  · have h1 := hs1 ⟨z, hz⟩ hzT
    rw [← hYe.map_nhds_eq ⟨z, hz⟩, eventually_map]
    filter_upwards [h1] with w hw
    rw [hs', hw]
    exact (hs' ⟨z, hz⟩).symm
  · obtain ⟨ε, hε⟩ := hs2 ⟨z, hz⟩ hzT _ _ _ (hsubBox Q P R h) hzQ
    refine ⟨ε, ?_⟩
    rw [← hYe.map_nhds_eq ⟨z, hz⟩, eventually_map]
    filter_upwards [hε] with w hw hwT
    rw [hs', hw hwT]
    rfl

end Star

end FreeBoundaryYau
