-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Parity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A smooth sheet divides a small neighborhood into two sides

Near a point of an embedded sheet in Euclidean space there is a function `h` with nonzero derivative whose zero set is
the sheet.  The sets where `h` is positive and where it is negative are connected in small neighborhoods.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `dh (u) > 0` at a zero `z` of `h`, then `h` is positive at `z + t u` for small `t > 0`. -/
theorem eventually_pos_of_fderiv {h : E → ℝ} {z u : E} (hd : DifferentiableAt ℝ h z) (h0 : h z = 0)
    (hu : 0 < fderiv ℝ h z u) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h (z + t • u) := by
  have h1 : HasDerivAt (fun t : ℝ => h (z + t • u)) (fderiv ℝ h z u) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    have h3 : HasFDerivAt h (fderiv ℝ h z) (z + (0 : ℝ) • u) := by simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  have h4 := h1.tendsto_slope_zero_right
  filter_upwards [h4.eventually (lt_mem_nhds hu), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at ht
  exact (pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 ht0)

theorem eventually_neg_of_fderiv {h : E → ℝ} {z u : E} (hd : DifferentiableAt ℝ h z) (h0 : h z = 0)
    (hu : fderiv ℝ h z u < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (z + t • u) < 0 := by
  have h1 := eventually_pos_of_fderiv (h := fun w => -h w) (u := u) hd.neg (by simp [h0])
    (by rw [fderiv_fun_neg]; simpa using hu)
  filter_upwards [h1] with t ht
  linarith

theorem tendsto_add_smul_cone (z u : E) :
    Tendsto (fun p : ℝ × E => z + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 z) := by
  have h1 : Continuous fun p : ℝ × E => z + p.1 • p.2 := by fun_prop
  have h2 := h1.tendsto (0, u)
  rw [zero_smul, add_zero, nhds_prod_eq] at h2
  exact h2.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)

/-- If `dh (u) > 0` at a zero `z` of `h`, then `h` is positive at `z + t w` for small `t > 0` and `w` near `u`. -/
theorem eventually_pos_of_fderiv_cone {h : E → ℝ} {z u : E} (hd : DifferentiableAt ℝ h z) (h0 : h z = 0)
    (hu : 0 < fderiv ℝ h z u) : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, 0 < h (z + p.1 • p.2) := by
  have hfst : Tendsto (Prod.fst : ℝ × E → ℝ) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝[>] 0) := tendsto_fst
  have hpos : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, 0 < p.1 := hfst.eventually self_mem_nhdsWithin
  have h1 : Tendsto (fun p : ℝ × E => p.1⁻¹ • (h (z + p.1 • p.2) - h z)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u)
      (𝓝 (fderiv ℝ h z u)) := by
    refine (hd.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim (l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (c := fun p : ℝ × E => p.1⁻¹)
      (d := fun p : ℝ × E => p.1 • p.2) ?_ (Eventually.of_forall fun p => mem_univ _) ?_
    · simpa using tendsto_add_smul_cone (0 : E) u
    · refine (tendsto_snd : Tendsto (Prod.snd : ℝ × E → E) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 u)).congr' ?_
      filter_upwards [hpos] with p hp
      rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  filter_upwards [h1.eventually (lt_mem_nhds hu), hpos] with p h2 h3
  rw [h0, sub_zero, smul_eq_mul] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (inv_pos.2 h3)

theorem eventually_neg_of_fderiv_cone {h : E → ℝ} {z u : E} (hd : DifferentiableAt ℝ h z) (h0 : h z = 0)
    (hu : fderiv ℝ h z u < 0) : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, h (z + p.1 • p.2) < 0 := by
  have h1 := eventually_pos_of_fderiv_cone (h := fun w => -h w) (u := u) hd.neg (by simp [h0])
    (by rw [fderiv_fun_neg]; simpa using hu)
  filter_upwards [h1] with p hp
  linarith

theorem tendsto_add_smul_nhdsGT (z u : E) : Tendsto (fun t : ℝ => z + t • u) (𝓝[>] 0) (𝓝 z) := by
  have h1 : Continuous fun t : ℝ => z + t • u := by fun_prop
  have h2 := h1.tendsto 0
  rw [zero_smul, add_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- The zero set of a function with nonzero derivative divides an open set into two sides. -/
theorem isBox_of_fderiv {T Q : Set E} {h : E → ℝ} (hQ : IsOpen Q) (hc : ContinuousOn h Q)
    (hd : ∀ z ∈ Q, DifferentiableAt ℝ h z) (hT : ∀ z ∈ Q, z ∈ T ↔ h z = 0) (e : E)
    (he : ∀ z ∈ Q, 0 < fderiv ℝ h z e) : IsBox T Q (Q ∩ {z | 0 < h z}) (Q ∩ {z | h z < 0}) where
  isOpen := hQ
  isOpen_left := hc.isOpen_inter_preimage hQ isOpen_Ioi
  isOpen_right := hc.isOpen_inter_preimage hQ isOpen_Iio
  disjoint := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    exact lt_asymm (show 0 < h z from h1) (show h z < 0 from h2)
  union := by
    ext z
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun h3 => (h2 : 0 < h z).ne' ((hT z h1).1 h3)⟩
      · exact ⟨h1, fun h3 => (h2 : h z < 0).ne ((hT z h1).1 h3)⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne (fun h3 => h2 ((hT z h1).2 h3)) with h3 | h3
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl ⟨h1, h3⟩
  mem_left := by
    rintro z ⟨hz, hzT⟩
    refine mem_closure_of_tendsto (tendsto_add_smul_nhdsGT z e) ?_
    filter_upwards [eventually_pos_of_fderiv (hd z hz) ((hT z hz).1 hzT) (he z hz),
      (tendsto_add_smul_nhdsGT z e).eventually (hQ.mem_nhds hz)] with t h1 h2
    exact ⟨h2, h1⟩
  mem_right := by
    rintro z ⟨hz, hzT⟩
    refine mem_closure_of_tendsto (tendsto_add_smul_nhdsGT z (-e)) ?_
    filter_upwards [eventually_neg_of_fderiv (hd z hz) ((hT z hz).1 hzT)
      (by rw [map_neg]; exact neg_neg_of_pos (he z hz)),
      (tendsto_add_smul_nhdsGT z (-e)).eventually (hQ.mem_nhds hz)] with t h1 h2
    exact ⟨h2, h1⟩

end Sides

/-- **The local form of a sheet.**  Let `G` be an immersion at `0` whose image is `T` near `z₀ = G 0`, and let `e` be transverse
to it.  Then `T` is near `z₀` the zero set of a function `h` with `dh (e) > 0`.  The points near `z₀` are
`G p + h z • e` with `p` near `0`, and the two sides of `T` are connected in arbitrarily small neighborhoods. -/
theorem exists_graph_box {n : ℕ} {G : Euc n → Euc (n + 1)} (hG : ContDiffAt ℝ 1 G 0)
    (hinj : Function.Injective (fderiv ℝ G 0)) {e : Euc (n + 1)} (he : ∀ p, fderiv ℝ G 0 p ≠ e)
    {T : Set (Euc (n + 1))} (hT1 : ∀ᶠ y in 𝓝 (0 : Euc n), G y ∈ T)
    (hT2 : ∀ V ∈ 𝓝 (0 : Euc n), ∀ᶠ z in 𝓝 (G 0), z ∈ T → ∃ y ∈ V, G y = z)
    {V₀ : Set (Euc n)} (hV₀ : V₀ ∈ 𝓝 0) {N₀ : Set (Euc (n + 1))} (hN₀ : N₀ ∈ 𝓝 (G 0)) :
    ∃ (h : Euc (n + 1) → ℝ) (O : Set (Euc (n + 1))), IsOpen O ∧ G 0 ∈ O ∧ O ⊆ N₀ ∧
      (∀ z ∈ O, ContDiffAt ℝ 1 h z) ∧ (∀ z ∈ O, z ∈ T ↔ h z = 0) ∧ (∀ z ∈ O, 0 < fderiv ℝ h z e) ∧
      (∀ z ∈ O, ∃ p ∈ V₀, z = G p + h z • e) ∧
      ∀ N ∈ 𝓝 (G 0), ∃ Q, IsOpen Q ∧ G 0 ∈ Q ∧ Q ⊆ N ∧ Q ⊆ O ∧
        IsPreconnected (Q ∩ {z | 0 < h z}) ∧ IsPreconnected (Q ∩ {z | h z < 0}) := by
  set G' := fderiv ℝ G 0 with hG'
  let Ψ : Euc n × ℝ → Euc (n + 1) := fun q => G q.1 + q.2 • e
  have hΨ0 : Ψ (0, 0) = G 0 := by simp [Ψ]
  let L : Euc n × ℝ →L[ℝ] Euc (n + 1) :=
    G'.comp (ContinuousLinearMap.fst ℝ (Euc n) ℝ) + (ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight e
  have hLv : ∀ q, L q = G' q.1 + q.2 • e := fun q => rfl
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, t⟩ hq
    rw [hLv] at hq
    have ht : t = 0 := by
      by_contra ht
      refine he (-(t⁻¹ • p)) ?_
      have h1 : G' p = -(t • e) := eq_neg_of_add_eq_zero_left hq
      rw [map_neg, map_smul, h1, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ ht, one_smul]
    subst ht
    have h1 : G' p = 0 := by simpa using hq
    have h2 : p = 0 := hinj (by rw [h1, map_zero])
    rw [h2]
    rfl
  have hfin : Module.finrank ℝ (Euc n × ℝ) = Module.finrank ℝ (Euc (n + 1)) := by
    simp [Module.finrank_prod]
  let Le : (Euc n × ℝ) ≃L[ℝ] Euc (n + 1) :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L : Euc n × ℝ →ₗ[ℝ] Euc (n + 1)) hLinj hfin).toContinuousLinearEquiv
  have hLe : (Le : Euc n × ℝ →L[ℝ] Euc (n + 1)) = L := by
    exact ContinuousLinearMap.ext fun q => rfl
  have hG0 : HasFDerivAt G G' 0 := (hG.differentiableAt (by simp)).hasFDerivAt
  have hΨs : ContDiffAt ℝ 1 Ψ (0, 0) :=
    (ContDiffAt.comp (g := G) (0, 0) hG contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hΨd : HasFDerivAt Ψ (Le : Euc n × ℝ →L[ℝ] Euc (n + 1)) (0, 0) := by
    rw [hLe]
    have h1 : HasFDerivAt (fun q : Euc n × ℝ => G q.1) (G'.comp (ContinuousLinearMap.fst ℝ (Euc n) ℝ)) (0, 0) :=
      HasFDerivAt.comp (g := G) (0, 0) hG0 hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : Euc n × ℝ => q.2 • e) ((ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight e) (0, 0) :=
      ((ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight e).hasFDerivAt
    exact h1.add h2
  let θ := hΨs.toOpenPartialHomeomorph Ψ hΨd (by simp)
  have hθ : ∀ q, θ q = Ψ q := fun q => rfl
  have hsrc : ((0 : Euc n), (0 : ℝ)) ∈ θ.source := hΨs.mem_toOpenPartialHomeomorph_source hΨd (by simp)
  have htgt : G 0 ∈ θ.target := by
    have h1 := θ.map_source hsrc
    rwa [hθ, hΨ0] at h1
  have hsymm0 : θ.symm (G 0) = (0, 0) := by
    have h1 := θ.left_inv hsrc
    rwa [hθ, hΨ0] at h1
  have hsymmc : ContDiffAt ℝ 1 θ.symm (G 0) := by
    refine θ.contDiffAt_symm (f₀' := Le) htgt ?_ ?_
    · rw [hsymm0]; exact hΨd
    · rw [hsymm0]; exact hΨs
  let h : Euc (n + 1) → ℝ := fun z => (θ.symm z).2
  have hhc : ContDiffAt ℝ 1 h (G 0) := contDiffAt_snd.comp (G 0) hsymmc
  have hsymmt : Tendsto θ.symm (𝓝 (G 0)) (𝓝 (0, 0)) := by
    have h1 := (θ.continuousAt_symm htgt).tendsto
    rwa [hsymm0] at h1
  have hhΨ : ∀ q ∈ θ.source, h (Ψ q) = q.2 := fun q hq => by
    change (θ.symm (θ q)).2 = q.2
    rw [θ.left_inv hq]
  -- the derivative of `h` in the direction `e`
  have hder : fderiv ℝ h (G 0) e = 1 := by
    have h1 : HasDerivAt (fun t : ℝ => h (G 0 + t • e)) (fderiv ℝ h (G 0) e) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => G 0 + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (G 0)
      have h3 : HasFDerivAt h (fderiv ℝ h (G 0)) (G 0 + (0 : ℝ) • e) := by
        simpa using (hhc.differentiableAt (by simp)).hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h4 : HasDerivAt (fun t : ℝ => h (G 0 + t • e)) 1 0 := by
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
      have h5 : Continuous fun t : ℝ => ((0 : Euc n), t) := by fun_prop
      filter_upwards [h5.continuousAt.preimage_mem_nhds (θ.open_source.mem_nhds hsrc)] with t ht
      exact hhΨ (0, t) ht
    exact h1.unique h4
  -- a neighborhood where everything holds
  obtain ⟨O₁, hO₁, hO₁o, hzO₁⟩ := _root_.eventually_nhds_iff.1 (hhc.eventually (by simp))
  have hfdc : ContinuousAt (fun z => fderiv ℝ h z e) (G 0) := by
    have h1 : ContDiffOn ℝ 1 h O₁ := fun z hz => (hO₁ z hz).contDiffWithinAt
    exact ((h1.continuousOn_fderiv_of_isOpen hO₁o (by simp)).continuousAt
      (hO₁o.mem_nhds hzO₁)).clm_apply continuousAt_const
  have hV₁ : {y : Euc n | (y, (0 : ℝ)) ∈ θ.source} ∈ 𝓝 (0 : Euc n) := by
    have h5 : Continuous fun y : Euc n => (y, (0 : ℝ)) := by fun_prop
    exact h5.continuousAt.preimage_mem_nhds (θ.open_source.mem_nhds hsrc)
  have hfst : Tendsto (fun z => (θ.symm z).1) (𝓝 (G 0)) (𝓝 0) := (continuous_fst.tendsto (0, 0)).comp hsymmt
  have hev : ∀ᶠ z in 𝓝 (G 0), z ∈ O₁ ∧ z ∈ N₀ ∧ 0 < fderiv ℝ h z e ∧ z ∈ θ.target ∧ (θ.symm z).1 ∈ V₀ ∧
      G (θ.symm z).1 ∈ T ∧ (z ∈ T → ∃ y ∈ {y : Euc n | (y, (0 : ℝ)) ∈ θ.source}, G y = z) := by
    have hpos : ∀ᶠ z in 𝓝 (G 0), 0 < fderiv ℝ h z e :=
      hfdc.eventually (lt_mem_nhds (show 0 < fderiv ℝ h (G 0) e by rw [hder]; exact one_pos))
    filter_upwards [hO₁o.mem_nhds hzO₁, hN₀, hpos,
      θ.open_target.mem_nhds htgt, hfst.eventually hV₀, hfst.eventually hT1, hT2 _ hV₁] with z h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1 hev
  have hrep : ∀ z ∈ O, z = G (θ.symm z).1 + h z • e := fun z hz => (θ.right_inv (hO z hz).2.2.2.1).symm
  refine ⟨h, O, hOo, hzO, fun z hz => (hO z hz).2.1, fun z hz => hO₁ z (hO z hz).1, fun z hz => ⟨fun hzT => ?_, fun h0 => ?_⟩,
    fun z hz => (hO z hz).2.2.1, fun z hz => ⟨_, (hO z hz).2.2.2.2.1, hrep z hz⟩, fun N hN => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (hO z hz).2.2.2.2.2.2 hzT
    have h1 := hhΨ (y, 0) hy
    simpa [Ψ] using h1
  · have h1 := hrep z hz
    rw [h0, zero_smul, add_zero] at h1
    rw [h1]
    exact (hO z hz).2.2.2.2.2.1
  · have hpre : θ.source ∩ Ψ ⁻¹' (N ∩ O) ∈ 𝓝 ((0 : Euc n), (0 : ℝ)) := by
      refine inter_mem (θ.open_source.mem_nhds hsrc) (hΨs.continuousAt.preimage_mem_nhds ?_)
      rw [hΨ0]
      exact inter_mem hN (hOo.mem_nhds hzO)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hpre
    have hbs : ball ((0 : Euc n), (0 : ℝ)) ρ ⊆ θ.source := fun q hq => (hball hq).1
    have hside : ∀ D : Set ℝ, Convex ℝ D → IsPreconnected ((θ '' ball ((0 : Euc n), (0 : ℝ)) ρ) ∩ {z | h z ∈ D}) := by
      intro D hD
      have h1 : (θ '' ball ((0 : Euc n), (0 : ℝ)) ρ) ∩ {z | h z ∈ D} =
          θ '' (ball ((0 : Euc n), (0 : ℝ)) ρ ∩ Prod.snd ⁻¹' D) := by
        ext z
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, h2⟩
          have h3 : h (θ q) = q.2 := hhΨ q (hbs hq)
          exact ⟨q, ⟨hq, by rw [mem_preimage, ← h3]; exact h2⟩, rfl⟩
        · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
          have h3 : h (θ q) = q.2 := hhΨ q (hbs hq)
          exact ⟨⟨q, hq, rfl⟩, by rw [mem_ofPred_eq, h3]; exact h2⟩
      rw [h1]
      have h4 : Convex ℝ (ball ((0 : Euc n), (0 : ℝ)) ρ ∩ Prod.snd ⁻¹' D) :=
        (convex_ball _ _).inter (hD.linear_preimage (LinearMap.snd ℝ (Euc n) ℝ))
      exact h4.isPreconnected.image _ (θ.continuousOn.mono (inter_subset_left.trans hbs))
    refine ⟨θ '' ball ((0 : Euc n), (0 : ℝ)) ρ, θ.isOpen_image_of_subset_source isOpen_ball hbs,
      ⟨(0, 0), mem_ball_self hρ, hΨ0⟩, ?_, ?_, hside (Ioi 0) (convex_Ioi 0), hside (Iio 0) (convex_Iio 0)⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hball hq).2.1
    · rintro _ ⟨q, hq, rfl⟩
      exact (hball hq).2.2

end FreeBoundaryYau
