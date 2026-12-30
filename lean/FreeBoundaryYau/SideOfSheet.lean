-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.SheetBox
public import FreeBoundaryYau.ChartFrame
public import FreeBoundaryYau.Regular
public import FreeBoundaryYau.TangentPlane

/-!
# The sides of a hypersurface in a chart

An interior sheet of `S` near a point of the domain of the preferred chart at `x`: its parametrization in the chart, the function `h` that
defines it, and the rule for the sign of a side function in the direction of a normal vector.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

section Functional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear function that vanishes on a hyperplane with unit normal `ν` is a multiple of the inner product
with `ν`. -/
theorem functional_eq_inner_mul {m : ℕ} {P : Submodule ℝ V} (hV : finrank ℝ V = m + 1) (hP : finrank ℝ P = m)
    {ν : V} (hν : ‖ν‖ = 1) (hperp : ∀ v ∈ P, inner ℝ ν v = 0) {l : V → ℝ} (hadd : ∀ v w, l (v + w) = l v + l w)
    (hsmul : ∀ (a : ℝ) v, l (a • v) = a * l v) (hl : ∀ v ∈ P, l v = 0) (w : V) :
    l w = inner ℝ ν w * l ν := by
  have hν0 : ν ≠ 0 := fun h => by simp [h] at hν
  have hle : P ≤ (ℝ ∙ ν)ᗮ := fun v hv => Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hperp v hv)
  have hfin : finrank ℝ ((ℝ ∙ ν)ᗮ : Submodule ℝ V) = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    rw [finrank_span_singleton hν0, hV] at h1
    omega
  have heq : P = (ℝ ∙ ν)ᗮ := Submodule.eq_of_le_of_finrank_eq hle (hP.trans hfin.symm)
  have hmem : w - (inner ℝ ν w : ℝ) • ν ∈ P := by
    rw [heq, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hν]
    ring
  have h2 := hl _ hmem
  have h3 : l w = l (w - (inner ℝ ν w : ℝ) • ν) + l ((inner ℝ ν w : ℝ) • ν) := by
    rw [← hadd, sub_add_cancel]
  rw [h3, h2, hsmul, zero_add]

/-- Two unit normals of a hyperplane agree up to the sign. -/
theorem eq_or_eq_neg_of_normal {m : ℕ} {P : Submodule ℝ V} (hV : finrank ℝ V = m + 1) (hP : finrank ℝ P = m)
    {ν μ : V} (hν : ‖ν‖ = 1) (hμ : ‖μ‖ = 1) (hνP : ∀ v ∈ P, inner ℝ ν v = 0) (hμP : ∀ v ∈ P, inner ℝ μ v = 0) :
    μ = ν ∨ μ = -ν := by
  have h1 : ∀ w, inner ℝ μ w = inner ℝ ν w * inner ℝ μ ν := functional_eq_inner_mul hV hP hν hνP
    (fun v w => inner_add_right _ _ _) (fun a v => inner_smul_right _ _ _) hμP
  have h2 : μ = (inner ℝ μ ν : ℝ) • ν := by
    refine ext_inner_right ℝ fun w => ?_
    rw [h1 w, inner_smul_left]
    simp [mul_comm]
  have h3 : |(inner ℝ μ ν : ℝ)| = 1 := by
    have h4 := congrArg norm h2
    rw [norm_smul, hμ, hν, mul_one, Real.norm_eq_abs] at h4
    exact h4.symm
  rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4
  · left; rw [h2, h4, one_smul]
  · right; rw [h2, h4, neg_one_smul]

end Functional

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- The vector `v` at `q` in the preferred chart at `x`. -/
def chartVec (x q : M) (v : TangentSpace (𝓡∂ (n + 1)) q) : Euc (n + 1) :=
  mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) q v

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem chartVec_add (x q : M) (v w : TangentSpace (𝓡∂ (n + 1)) q) :
    chartVec x q (v + w) = chartVec x q v + chartVec x q w :=
  map_add (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) q) v w

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem chartVec_smul (x q : M) (a : ℝ) (v : TangentSpace (𝓡∂ (n + 1)) q) :
    chartVec x q (a • v) = a • chartVec x q v :=
  map_smul (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) q) a v

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem chartVec_neg (x q : M) (v : TangentSpace (𝓡∂ (n + 1)) q) : chartVec x q (-v) = -chartVec x q v :=
  map_neg (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) q) v

theorem chartVec_bijective {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source) :
    Function.Bijective (chartVec (n := n) x q) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ (n + 1)) hq
  have h1 : chartVec (n := n) x q = L := by
    funext v
    unfold chartVec
    rw [← hL]
    rfl
  rw [h1]
  exact L.bijective

/-- A continuous field is continuous in the chart. -/
theorem continuousAt_chartVec {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source) {ν : Field n M}
    (hν : ContinuousAt (fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) q) :
    ContinuousAt (fun y => chartVec x y (ν y)) q := by
  rw [extChartAt_source] at hq
  let t := trivializationAt (Euc (n + 1)) (TangentSpace (𝓡∂ (n + 1)) : M → Type _) x
  have hb : t.baseSet = (chartAt (EuclideanHalfSpace (n + 1)) x).source :=
    TangentBundle.trivializationAt_baseSet x
  have h1 : ContinuousAt t (⟨q, ν q⟩ : TangentBundle (𝓡∂ (n + 1)) M) := by
    refine t.toOpenPartialHomeomorph.continuousAt ?_
    rw [t.mem_source, hb]
    exact hq
  have h2 : ContinuousAt (fun y => (t (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)).2) q :=
    continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun y => (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) h1 hν)
  refine h2.congr ?_
  filter_upwards [(chartAt (EuclideanHalfSpace (n + 1)) x).open_source.mem_nhds hq] with y hy
  have h3 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡∂ (n + 1)) hy
  have h4 : t.continuousLinearMapAt ℝ y (ν y) = (t (⟨y, ν y⟩ : TangentBundle (𝓡∂ (n + 1)) M)).2 := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos (by rw [hb]; exact hy)]
  rw [← h4, h3]
  rfl

/-- `G` parametrizes `S` near `q` in the preferred chart at `x`. -/
structure SheetParam (S : Set M) (x q : M) (G : Euc n → Euc (n + 1)) : Prop where
  zero : G 0 = extChartAt (𝓡∂ (n + 1)) x q
  contDiff : ContDiffAt ℝ 1 G 0
  injective : Function.Injective (fderiv ℝ G 0)
  mem : ∀ᶠ y in 𝓝 (0 : Euc n), G y ∈ chartSet (n := n) x S
  surj : ∀ V ∈ 𝓝 (0 : Euc n), ∀ᶠ z in 𝓝 (G 0), z ∈ chartSet x S → ∃ y ∈ V, G y = z
  tangent : ∀ᶠ y in 𝓝 (0 : Euc n), ∀ v ∈ tangentPlane n S (chartInv x (G y)),
    ∃ w, fderiv ℝ G y w = chartVec x (chartInv x (G y)) v

theorem IsInteriorSheet.exists_param {S : Set M} {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (h : IsInteriorSheet n S q) : ∃ G : Euc n → Euc (n + 1), SheetParam S x q G := by
  obtain ⟨F, W, hW, hF0, hF, hF', hFe, hFS⟩ := h
  have h0 : (0 : Euc n) ∈ ball (0 : Euc n) 1 := mem_ball_self one_pos
  have hFa : ∀ y ∈ ball (0 : Euc n) 1, ContMDiffAt (𝓡 n) (𝓡∂ (n + 1)) ∞ F y := fun y hy =>
    hF.contMDiffAt (isOpen_ball.mem_nhds hy)
  have hsrcO : IsOpen (extChartAt (𝓡∂ (n + 1)) x).source := isOpen_extChartAt_source x
  have hnear : ∀ᶠ y in 𝓝 (0 : Euc n), y ∈ ball (0 : Euc n) 1 ∧ F y ∈ (extChartAt (𝓡∂ (n + 1)) x).source :=
    (isOpen_ball.eventually_mem h0).and
      ((hFa 0 h0).continuousAt.eventually (by rw [hF0]; exact hsrcO.mem_nhds hq))
  let G : Euc n → Euc (n + 1) := fun y => extChartAt (𝓡∂ (n + 1)) x (F y)
  have hGm : ∀ y ∈ ball (0 : Euc n) 1, F y ∈ (extChartAt (𝓡∂ (n + 1)) x).source →
      ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ∞ G y := fun y hy hys =>
    ContMDiffAt.comp (g := extChartAt (𝓡∂ (n + 1)) x) y
      (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hys)) (hFa y hy)
  have hGd : ∀ y ∈ ball (0 : Euc n) 1, F y ∈ (extChartAt (𝓡∂ (n + 1)) x).source →
      ∀ w, fderiv ℝ G y w = chartVec x (F y) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y w) := by
    intro y hy hys w
    have h1 : mfderiv (𝓡 n) 𝓘(ℝ, Euc (n + 1)) G y =
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, Euc (n + 1)) (extChartAt (𝓡∂ (n + 1)) x) (F y)).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) F y) :=
      mfderiv_comp y (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hys))
        ((hFa y hy).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact congrArg (fun T => T w) h1
  have hqs : F 0 ∈ (extChartAt (𝓡∂ (n + 1)) x).source := by rw [hF0]; exact hq
  refine ⟨G, ⟨by simp only [G, hF0], ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (contMDiffAt_iff_contDiffAt.1 (hGm 0 h0 hqs)).of_le (by simp)
  · intro v w hvw
    rw [hGd 0 h0 hqs, hGd 0 h0 hqs] at hvw
    exact hF' 0 h0 ((chartVec_bijective hqs).1 hvw)
  · filter_upwards [hnear] with y hy
    refine ⟨(extChartAt (𝓡∂ (n + 1)) x).map_source hy.2, ?_⟩
    have h1 : chartInv x (G y) = F y := (extChartAt (𝓡∂ (n + 1)) x).left_inv hy.2
    rw [h1]
    have h2 : F y ∈ S ∩ W := by rw [← hFS]; exact ⟨y, hy.1, rfl⟩
    exact h2.1
  · intro V hV
    have hVB : (Subtype.val : ball (0 : Euc n) 1 → Euc n) ⁻¹' V ∈ 𝓝 (⟨0, h0⟩ : ball (0 : Euc n) 1) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hV
    rw [hFe.isInducing.nhds_eq_comap] at hVB
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hVB
    change U ∈ 𝓝 (F 0) at hU
    have hF0W : F 0 ∈ S ∩ W := by rw [← hFS]; exact ⟨0, h0, rfl⟩
    have h1 : ContinuousWithinAt (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x).target (G 0) :=
      continuousOn_extChartAt_symm x _ ((extChartAt (𝓡∂ (n + 1)) x).map_source hqs)
    have h2 : (extChartAt (𝓡∂ (n + 1)) x).symm (G 0) = F 0 := (extChartAt (𝓡∂ (n + 1)) x).left_inv hqs
    have h3 : ∀ᶠ z in 𝓝[(extChartAt (𝓡∂ (n + 1)) x).target] (G 0),
        (extChartAt (𝓡∂ (n + 1)) x).symm z ∈ W ∩ U := by
      refine h1.eventually ?_
      rw [h2]
      exact inter_mem (hW.mem_nhds hF0W.2) hU
    filter_upwards [eventually_nhdsWithin_iff.1 h3] with z hz hzS
    have hz' := hz hzS.1
    have h4 : chartInv x z ∈ F '' ball 0 1 := by rw [hFS]; exact ⟨hzS.2, hz'.1⟩
    obtain ⟨y, hy, hyz⟩ := h4
    refine ⟨y, @hUV ⟨y, hy⟩ (by rw [mem_preimage]; change F y ∈ U; rw [hyz]; exact hz'.2), ?_⟩
    simp only [G, hyz]
    exact (extChartAt (𝓡∂ (n + 1)) x).right_inv hzS.1
  · filter_upwards [hnear] with y hy
    have h1 : chartInv x (G y) = F y := (extChartAt (𝓡∂ (n + 1)) x).left_inv hy.2
    rw [h1]
    intro v hv
    rw [tangentPlane_eq_range n hW hF hF' hFe hFS hy.1] at hv
    obtain ⟨w, rfl⟩ := hv
    exact ⟨w, hGd y hy.1 hy.2 w⟩

/-- **The defining function of a sheet in the chart**, with a vector `e` transverse to the sheet.  Its derivative vanishes
on the tangent planes. -/
theorem SheetParam.exists_side {S : Set M} {x q : M} {G : Euc n → Euc (n + 1)} (hG : SheetParam S x q G)
    {e : Euc (n + 1)} (he : ∀ p, fderiv ℝ G 0 p ≠ e) {V₀ : Set (Euc n)} (hV₀ : V₀ ∈ 𝓝 0)
    {N₀ : Set (Euc (n + 1))} (hN₀ : N₀ ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x q)) :
    ∃ (h : Euc (n + 1) → ℝ) (Q : Set (Euc (n + 1))), IsOpen Q ∧ extChartAt (𝓡∂ (n + 1)) x q ∈ Q ∧ Q ⊆ N₀ ∧
      (∀ z ∈ Q, ContDiffAt ℝ 1 h z) ∧ (∀ z ∈ Q, z ∈ chartSet x S ↔ h z = 0) ∧ (∀ z ∈ Q, 0 < fderiv ℝ h z e) ∧
      (∀ z ∈ Q, ∃ p ∈ V₀, z = G p + h z • e) ∧
      (∀ z ∈ Q, z ∈ chartSet x S → ∀ v ∈ tangentPlane n S (chartInv x z),
        fderiv ℝ h z (chartVec x (chartInv x z) v) = 0) ∧
      IsPreconnected (Q ∩ {z | 0 < h z}) ∧ IsPreconnected (Q ∩ {z | h z < 0}) := by
  rw [← hG.zero] at hN₀ ⊢
  obtain ⟨h, O, hO, h0O, hON, hs, hz, hd, hrep, hbox⟩ :=
    exists_graph_box hG.contDiff hG.injective he hG.mem hG.surj hV₀ hN₀
  -- near `0` the function `h ∘ G` vanishes
  have h1 : ∀ᶠ y in 𝓝 (0 : Euc n), h (G y) = 0 := by
    filter_upwards [hG.mem, hG.contDiff.continuousAt.eventually (hO.mem_nhds h0O)] with y h2 h3
    exact (hz _ h3).1 h2
  have h2 : ∀ᶠ y in 𝓝 (0 : Euc n), G y ∈ O ∧ DifferentiableAt ℝ G y ∧ (∀ᶠ w in 𝓝 y, h (G w) = 0) ∧
      ∀ v ∈ tangentPlane n S (chartInv x (G y)), ∃ w, fderiv ℝ G y w = chartVec x (chartInv x (G y)) v := by
    filter_upwards [hG.contDiff.continuousAt.eventually (hO.mem_nhds h0O),
      hG.contDiff.eventually (by simp), h1.eventually_nhds, hG.tangent] with y h3 h4 h5 h6
    exact ⟨h3, h4.differentiableAt (by simp), h5, h6⟩
  have h3 := hG.surj _ h2
  obtain ⟨N, hN, hNo, h0N⟩ := _root_.eventually_nhds_iff.1 h3
  obtain ⟨Q, hQ, h0Q, hQN, hQO, hP, hR⟩ := hbox N (hNo.mem_nhds h0N)
  refine ⟨h, Q, hQ, h0Q, hQO.trans hON, fun z hzQ => hs z (hQO hzQ), fun z hzQ => hz z (hQO hzQ),
    fun z hzQ => hd z (hQO hzQ), fun z hzQ => hrep z (hQO hzQ), fun z hzQ hzS v hv => ?_, hP, hR⟩
  obtain ⟨y, ⟨hyO, hyd, hy0, hyt⟩, rfl⟩ := hN z (hQN hzQ) hzS
  obtain ⟨w, hw⟩ := hyt v hv
  rw [← hw]
  have h4 : fderiv ℝ (fun y => h (G y)) y = 0 := by
    have h5 : (fun y => h (G y)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hy0
    rw [h5.fderiv_eq, fderiv_const_apply]
  have h6 : fderiv ℝ (fun y => h (G y)) y = (fderiv ℝ h (G y)).comp (fderiv ℝ G y) :=
    fderiv_comp y ((hs _ hyO).differentiableAt (by simp)) hyd
  rw [h4] at h6
  exact (congrArg (fun T => T w) h6).symm

section Sign

variable {C Z T Q : Set (Euc (n + 1))} {s : Euc (n + 1) → ℤˣ} {h : Euc (n + 1) → ℝ} {e : Euc (n + 1)}

/-- **The sign of a side function near a sheet.**  Let `s` be constant near points outside `T` and change its sign across
`T`, in the open set `C` without `Z`, and let the positive side of `h` be connected and contained in `C`.  Then `s`
has a constant value `ε` on this side.  Moving from a point of `T` in a direction near `u` with `dh (u) > 0` leads to
the value `ε`, and with `dh (u) < 0` to the value `-ε`. -/
theorem exists_sign_of_side (hC : IsOpen C) (hZT : Z ∩ C ⊆ T)
    (hs1 : ∀ z ∈ C \ Z, z ∉ T → ∀ᶠ w in 𝓝 z, s w = s z)
    (hs2 : ∀ z ∈ C \ Z, z ∈ T → ∀ Q P R, IsBox T Q P R → z ∈ Q →
      ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ T → s w = ε * boxSign P w)
    (hQ : IsOpen Q) (hd : ∀ z ∈ Q, ContDiffAt ℝ 1 h z) (hT : ∀ z ∈ Q, z ∈ T ↔ h z = 0)
    (he : ∀ z ∈ Q, 0 < fderiv ℝ h z e) (hconn : IsPreconnected (Q ∩ {z | 0 < h z}))
    (hQC : ∀ z ∈ Q, 0 < h z → z ∈ C) :
    ∃ ε : ℤˣ, (∀ z ∈ Q, z ∈ T → ∀ u, 0 < fderiv ℝ h z u →
        ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, s (z + p.1 • p.2) = ε) ∧
      ∀ z ∈ Q, z ∈ T → z ∈ C \ Z → ∀ u, fderiv ℝ h z u < 0 →
        ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, s (z + p.1 • p.2) = -ε := by
  have hdiff : ∀ z ∈ Q, DifferentiableAt ℝ h z := fun z hz => (hd z hz).differentiableAt (by simp)
  have hcont : ContinuousOn h Q := fun z hz => (hdiff z hz).continuousAt.continuousWithinAt
  have hbox := isBox_of_fderiv hQ hcont hdiff hT e he
  have hout : ∀ z ∈ Q ∩ {z | 0 < h z}, z ∈ C \ Z ∧ z ∉ T := by
    rintro z ⟨hzQ, hz0 : 0 < h z⟩
    have h1 : z ∉ T := fun h1 => hz0.ne' ((hT z hzQ).1 h1)
    have h2 := hQC z hzQ hz0
    exact ⟨⟨h2, fun h3 => h1 (hZT ⟨h3, h2⟩)⟩, h1⟩
  have hsc : ContinuousOn s (Q ∩ {z | 0 < h z}) := fun z hz => by
    have h1 : ContinuousAt (fun _ : Euc (n + 1) => s z) z := continuousAt_const
    exact (h1.congr ((hs1 z (hout z hz).1 (hout z hz).2).mono fun w hw => hw.symm)).continuousWithinAt
  rcases (Q ∩ {z | 0 < h z}).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · -- without a positive side there is no point of `T` in `Q`
    have h1 : ∀ z ∈ Q, z ∉ T := fun z hz hzT => by
      have h2 := hbox.mem_left z ⟨hz, hzT⟩
      rw [hemp, closure_empty] at h2
      exact h2
    exact ⟨1, fun z hz hzT => absurd hzT (h1 z hz), fun z hz hzT => absurd hzT (h1 z hz)⟩
  have hconst : ∀ z ∈ Q ∩ {z | 0 < h z}, s z = s a := fun z hz => hconn.constant hsc hz ha
  refine ⟨s a, fun z hz hzT u hu => ?_, fun z hz hzT hzC u hu => ?_⟩
  · filter_upwards [eventually_pos_of_fderiv_cone (hdiff z hz) ((hT z hz).1 hzT) hu,
      (tendsto_add_smul_cone z u).eventually (hQ.mem_nhds hz)] with t h1 h2
    exact hconst _ ⟨h2, h1⟩
  · -- the box in `C`
    have hbox' := isBox_of_fderiv (Q := Q ∩ C) (hQ.inter hC) (hcont.mono inter_subset_left)
      (fun w hw => hdiff w hw.1) (fun w hw => hT w hw.1) e fun w hw => he w hw.1
    obtain ⟨ε, hε⟩ := hs2 z hzC hzT _ _ _ hbox' ⟨hz, hzC.1⟩
    have h1 : ε = s a := by
      have h2 := mem_closure_iff_frequently.1 (hbox.mem_left z ⟨hz, hzT⟩)
      obtain ⟨w, hw, h3⟩ := (h2.and_eventually hε).exists
      have h4 := h3 (hout w hw).2
      have h5 : w ∈ (Q ∩ C) ∩ {z | 0 < h z} := ⟨⟨hw.1, (hout w hw).1.1⟩, hw.2⟩
      rw [hconst w hw, boxSign, if_pos h5, mul_one] at h4
      exact h4.symm
    filter_upwards [eventually_neg_of_fderiv_cone (hdiff z hz) ((hT z hz).1 hzT) hu,
      (tendsto_add_smul_cone z u).eventually ((hQ.inter hC).mem_nhds ⟨hz, hzC.1⟩),
      (tendsto_add_smul_cone z u).eventually hε] with t h2 h3 h4
    have h5 : z + t.1 • t.2 ∉ T := fun h6 => h2.ne ((hT _ h3.1).1 h6)
    have h6 : z + t.1 • t.2 ∉ (Q ∩ C) ∩ {z | 0 < h z} := fun h7 => lt_asymm h2 h7.2
    rw [h4 h5, boxSign, if_neg h6, h1]
    simp

end Sign

end FreeBoundaryYau
