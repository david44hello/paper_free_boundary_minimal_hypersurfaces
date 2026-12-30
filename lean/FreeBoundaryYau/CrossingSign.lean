-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.ChartSign

/-!
# Signs on the manifold that change exactly across a hypersurface

The signs of the charts give signs on open subsets of the manifold.  Two of them agree near every point up to a constant factor.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

/-- The sign `σ` on the open set `W` is constant near the points of `W` outside `S` and `D`, and it changes across `S` at the points outside
`A` and `D`. -/
structure IsCrossingSign {X : Type*} [TopologicalSpace X] (D S A W : Set X) (σ : X → ℤˣ) : Prop where
  isOpen : IsOpen W
  const : ∀ q ∈ W, q ∉ D → q ∉ S → ∀ᶠ y in 𝓝 q, σ y = σ q
  change : ∀ q ∈ W, q ∉ D → q ∈ S → q ∉ A → ∀ N ∈ 𝓝 q, ∃ Q P R, IsBox S Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧
    q ∈ Q ∧ Q ⊆ N ∧ ∃ ε : ℤˣ, ∀ y ∈ Q, y ∉ S → σ y = ε * boxSign P y

private lemma crossing_open_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} {V : Set Y} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hV : IsOpen V) : IsOpen (U ∩ f ⁻¹' V) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxU := hU.mem_nhds hx.1
  exact inter_mem hxU ((hf.continuousAt hxU).preimage_mem_nhds (hV.mem_nhds hx.2))

private lemma crossing_refine_box {Y : Type*} [TopologicalSpace Y]
    {T : Set Y} {s : Y → ℤˣ} {z : Y} (hzT : z ∈ T)
    (hbox : ∀ U ∈ 𝓝 z, ∃ Q P R, IsBox T Q P R ∧ IsPreconnected P ∧
      IsPreconnected R ∧ z ∈ Q ∧ Q ⊆ U)
    (hs : ∀ Q P R, IsBox T Q P R → z ∈ Q →
      ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ T → s w = ε * boxSign P w)
    {N : Set Y} (hN : N ∈ 𝓝 z) :
    ∃ Q P R, IsBox T Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧
      z ∈ Q ∧ Q ⊆ N ∧ ∃ ε : ℤˣ, ∀ w ∈ Q, w ∉ T → s w = ε * boxSign P w := by
  obtain ⟨Q₀, P₀, R₀, b₀, _, _, hz₀, hQ₀⟩ := hbox N hN
  obtain ⟨ε, hε⟩ := hs Q₀ P₀ R₀ b₀ hz₀
  let V : Set Y := {w | w ∉ T → s w = ε * boxSign P₀ w}
  have hV : V ∈ 𝓝 z := hε
  obtain ⟨Q, P, R, b, hP, hR, hzQ, hQ⟩ :=
    hbox (Q₀ ∩ V) (inter_mem (b₀.isOpen.mem_nhds hz₀) hV)
  have hQQ : Q ⊆ Q₀ := fun _ hw => (hQ hw).1
  obtain ⟨δ, hδ⟩ := b₀.boxSign_eq b hP hR hQQ (z := z) ⟨hzQ, hzT⟩
  refine ⟨Q, P, R, b, hP, hR, hzQ, hQQ.trans hQ₀, ε * δ, ?_⟩
  intro w hw hwT
  have hwV : w ∈ V := (hQ hw).2
  calc
    s w = ε * boxSign P₀ w := hwV hwT
    _ = (ε * δ) * boxSign P w := by rw [hδ w hw hwT, mul_assoc]

private lemma crossing_image_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : PartialEquiv X Y) (hsrc : IsOpen e.source) (hf : ContinuousOn e e.source)
    {U : Set Y} (hU : IsOpen U) (hUt : U ⊆ e.target) :
    IsOpen (e.symm '' U) := by
  have heq : e.symm '' U = e.source ∩ e ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e.map_target (hUt hw), ?_⟩
      change e (e.symm w) ∈ U
      rw [e.right_inv (hUt hw)]
      exact hw
    · rintro ⟨hy, hyU⟩
      exact ⟨e y, hyU, e.left_inv hy⟩
  rw [heq]
  exact crossing_open_preimage hsrc hf hU

private lemma crossing_mem_closure_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} {w : Y} {U : Set Y}
    (hf : ContinuousAt f w) (hw : w ∈ closure U) :
    f w ∈ closure (f '' U) := by
  rw [_root_.mem_closure_iff] at hw ⊢
  intro V hV hwV
  obtain ⟨O, hOV, hO, hwO⟩ :=
    mem_nhds_iff.mp (hf.preimage_mem_nhds (hV.mem_nhds hwV))
  obtain ⟨v, hvO, hvU⟩ := hw O hO hwO
  exact ⟨f v, hOV hvO, v, hvU, rfl⟩

private lemma crossing_transport_box {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : PartialEquiv X Y) (hsrc : IsOpen e.source) (hf : ContinuousOn e e.source)
    (hg : ContinuousOn e.symm e.target)
    {S : Set X} {T Q P R : Set Y}
    (hT : ∀ w ∈ e.target, w ∈ T ↔ e.symm w ∈ S)
    (b : IsBox T Q P R) (hQt : Q ⊆ e.target)
    (hP : IsPreconnected P) (hR : IsPreconnected R) :
    IsBox S (e.symm '' Q) (e.symm '' P) (e.symm '' R) ∧
      IsPreconnected (e.symm '' P) ∧ IsPreconnected (e.symm '' R) ∧
      ∀ w ∈ Q, boxSign (e.symm '' P) (e.symm w) = boxSign P w := by
  have hUt : P ∪ R ⊆ e.target := by
    rw [b.union]
    exact fun _ hw => hQt hw.1
  have hPt : P ⊆ e.target := fun _ hw => hUt (Or.inl hw)
  have hRt : R ⊆ e.target := fun _ hw => hUt (Or.inr hw)
  have hmem : ∀ {A : Set Y}, A ⊆ e.target → ∀ {w : Y}, w ∈ e.target →
      (e.symm w ∈ e.symm '' A ↔ w ∈ A) := by
    intro A hA w hw
    constructor
    · rintro ⟨v, hv, hvw⟩
      have heq : v = w := by
        have he := congrArg (fun y => e y) hvw
        rw [e.right_inv (hA hv), e.right_inv hw] at he
        exact he
      exact heq ▸ hv
    · intro hwA
      exact ⟨w, hwA, rfl⟩
  have hcont : ∀ w ∈ Q, ContinuousAt e.symm w := by
    intro w hw
    exact (hg.mono hQt).continuousAt (b.isOpen.mem_nhds hw)
  refine ⟨⟨crossing_image_open e hsrc hf b.isOpen hQt,
    crossing_image_open e hsrc hf b.isOpen_left hPt,
    crossing_image_open e hsrc hf b.isOpen_right hRt, ?_, ?_, ?_, ?_⟩,
    hP.image _ (hg.mono hPt), hR.image _ (hg.mono hRt), ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro y ⟨w, hw, rfl⟩ hy
    exact Set.disjoint_left.mp b.disjoint hw ((hmem hRt (hPt hw)).mp hy)
  · rw [← Set.image_union, b.union]
    ext y
    constructor
    · rintro ⟨w, ⟨hw, hwT⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun hyS => hwT ((hT w (hQt hw)).mpr hyS)⟩
    · rintro ⟨⟨w, hw, rfl⟩, hyS⟩
      exact ⟨w, ⟨hw, fun hwT => hyS ((hT w (hQt hw)).mp hwT)⟩, rfl⟩
  · rintro y ⟨⟨w, hw, rfl⟩, hyS⟩
    exact crossing_mem_closure_image (hcont w hw)
      (b.mem_left w ⟨hw, (hT w (hQt hw)).mpr hyS⟩)
  · rintro y ⟨⟨w, hw, rfl⟩, hyS⟩
    exact crossing_mem_closure_image (hcont w hw)
      (b.mem_right w ⟨hw, (hT w (hQt hw)).mpr hyS⟩)
  · intro w hw
    unfold boxSign
    by_cases hwP : w ∈ P
    · have him : e.symm w ∈ e.symm '' P := (hmem hPt (hQt hw)).mpr hwP
      rw [if_pos him, if_pos hwP]
    · have him : e.symm w ∉ e.symm '' P :=
        fun hm => hwP ((hmem hPt (hQt hw)).mp hm)
      rw [if_neg him, if_neg hwP]

private lemma crossing_transverse {n : ℕ} {D : Euc n →L[ℝ] Euc (n + 1)}
    (hi : Function.Injective D) :
    ∃ e : Euc (n + 1), ∀ p, D p ≠ e := by
  by_contra h
  have hs : Function.Surjective D := by
    intro e
    by_contra he
    exact h ⟨e, fun p hp => he ⟨p, hp⟩⟩
  have hd : ∀ k : ℕ, finrank ℝ (Euc k) = k := by
    intro k
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis,
      Fintype.card_fin]
  have heq : finrank ℝ (Euc n) = finrank ℝ (Euc (n + 1)) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hi, hs⟩).finrank_eq
  rw [hd n, hd (n + 1)] at heq
  exact (Nat.lt_succ_self n).ne heq

private lemma crossing_chart_boxes {n : ℕ} {M : Type*} [EMetricSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {S : Set M} {x q : M} (hq : q ∈ (extChartAt (𝓡∂ (n + 1)) x).source)
    (hint : IsInteriorSheet n S q) :
    ∀ U ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) x q),
      ∃ Q P R, IsBox (chartSet (n := n) x S) Q P R ∧
        IsPreconnected P ∧ IsPreconnected R ∧
        extChartAt (𝓡∂ (n + 1)) x q ∈ Q ∧ Q ⊆ U := by
  obtain ⟨G, hG⟩ := IsInteriorSheet.exists_param hq hint
  obtain ⟨e, he⟩ := crossing_transverse (D := fderiv ℝ G 0) hG.injective
  intro U hU
  obtain ⟨f, Q, hQo, hzQ, hQU, hd, hT, hpos, _, _, hP, hR⟩ :=
    hG.exists_side he (V₀ := univ) univ_mem hU
  have hc : ContinuousOn f Q := by
    intro w hw
    exact (hd w hw).continuousAt.continuousWithinAt
  have hdiff : ∀ w ∈ Q, DifferentiableAt ℝ f w := by
    intro w hw
    exact (hd w hw).differentiableAt (by simp)
  exact ⟨Q, Q ∩ {w | 0 < f w}, Q ∩ {w | f w < 0},
    isBox_of_fderiv hQo hc hdiff hT e hpos, hP, hR, hzQ, hQU⟩

variable {n : ℕ} {M : Type*} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]

private lemma crossing_interior_sheet [NeZero n] {S : Set M} {q : M}
    (hD : q ∉ (𝓡∂ (n + 1)).boundary M) (hS : q ∈ S) (ha : q ∉ sing n S) :
    IsInteriorSheet n S q := by
  have hr : q ∈ reg n S := by
    by_contra h
    exact ha ⟨hS, h⟩
  rcases (show q ∈ regInterior n S ∨ q ∈ regBoundary n S from hr) with hi | hb
  · exact hi.2.1
  · obtain ⟨F, B, W, _, hB, _, h0, _, _, _, _, hF⟩ := hb.2.1
    have hbd := hF 0 hB rfl
    rw [h0] at hbd
    exact (hD hbd).elim

/-- The domain in the manifold that belongs to the half ball of radius `r` in the chart at `x`, with its boundary points. -/
def chartBall (x : M) (r : ℝ) : Set M :=
  (extChartAt (𝓡∂ (n + 1)) x).source ∩ extChartAt (𝓡∂ (n + 1)) x ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) x x) r

set_option backward.isDefEq.respectTransparency false in
/-- A sign in the chart is a sign on the manifold. -/
theorem IsChartSign.isCrossingSign [NeZero n] {S : Set M} {x : M} {r : ℝ} {s : Euc (n + 1) → ℤˣ}
    (h : IsChartSign S (sing n S) x r s) :
    IsCrossingSign ((𝓡∂ (n + 1)).boundary M) S (sing n S) (chartBall (n := n) x r)
      (fun q => s (extChartAt (𝓡∂ (n + 1)) x q)) := by
  let φ := extChartAt (𝓡∂ (n + 1)) x
  have hsrc : IsOpen φ.source := by
    apply isOpen_extChartAt_source
  have hc : ContinuousOn φ φ.source := by
    apply continuousOn_extChartAt
  have hi : ContinuousOn φ.symm φ.target := by
    apply continuousOn_extChartAt_symm
  have hopen : IsOpen (halfBall (n := n) x r) := by
    have hp : Continuous (fun z : Euc (n + 1) => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
    exact isOpen_ball.inter (isOpen_lt continuous_const hp)
  have hsub : halfBall (n := n) x r ⊆ φ.target := by
    intro z hz
    have hz0 : 0 < z 0 := hz.2
    have hz0' : 0 ≤ z 0 := hz0.le
    exact h.subset ⟨hz.1, hz0'⟩
  have hhalf : ∀ q ∈ chartBall (n := n) x r,
      q ∉ (𝓡∂ (n + 1)).boundary M → φ q ∈ halfBall (n := n) x r := by
    intro q hq hD
    have hne : (φ q) 0 ≠ 0 := by
      intro heq
      exact hD ((mem_boundary_iff (n := n) (x := x) hq.1).mpr heq)
    have hnonneg : 0 ≤ (φ q) 0 := boundaryCoord_nonneg (n := n) x hq.1
    exact ⟨hq.2, lt_of_le_of_ne hnonneg (Ne.symm hne)⟩
  have hset : ∀ (A : Set M) (q : M), q ∈ φ.source →
      (φ q ∈ chartSet (n := n) x A ↔ q ∈ A) := by
    intro A q hq
    change (φ q ∈ φ.target ∧ φ.symm (φ q) ∈ A) ↔ q ∈ A
    rw [φ.left_inv hq]
    exact and_iff_right (φ.map_source hq)
  refine ⟨crossing_open_preimage hsrc hc isOpen_ball, ?_, ?_⟩
  · intro q hq hD hS
    have ht : φ q ∉ chartSet (n := n) x S := by
      intro ht
      exact hS ((hset S q hq.1).mp ht)
    have ha : φ q ∉ chartSet (n := n) x (sing n S) := by
      intro ha
      exact hS ((hset (sing n S) q hq.1).mp ha).1
    have hcont : ContinuousAt φ q := hc.continuousAt (hsrc.mem_nhds hq.1)
    exact hcont.tendsto.eventually (h.const (φ q) ⟨hhalf q hq hD, ha⟩ ht)
  · intro q hq hD hS ha N hN
    have hz := hhalf q hq hD
    have ht : φ q ∈ chartSet (n := n) x S := (hset S q hq.1).mpr hS
    have hza : φ q ∉ chartSet (n := n) x (sing n S) := by
      intro hza
      exact ha ((hset (sing n S) q hq.1).mp hza)
    have hint : IsInteriorSheet n S q := crossing_interior_sheet hD hS ha
    have hcont : ContinuousAt φ.symm (φ q) :=
      (hi.mono hsub).continuousAt (hopen.mem_nhds hz)
    have hN' : N ∈ 𝓝 (φ.symm (φ q)) := by
      rw [φ.left_inv hq.1]
      exact hN
    have hU : halfBall (n := n) x r ∩ φ.symm ⁻¹' N ∈ 𝓝 (φ q) :=
      inter_mem (hopen.mem_nhds hz) (hcont.preimage_mem_nhds hN')
    obtain ⟨Q, P, R, b, hP, hR, hzQ, hQU, ε, hsign⟩ :=
      crossing_refine_box (s := s) ht (crossing_chart_boxes (x := x) hq.1 hint)
        (h.change (φ q) ⟨hz, hza⟩ ht) hU
    have hQt : Q ⊆ φ.target := fun _ hw => hsub (hQU hw).1
    have hT : ∀ w ∈ φ.target, w ∈ chartSet (n := n) x S ↔ φ.symm w ∈ S := by
      intro w hw
      exact ⟨fun hm => hm.2, fun hm => ⟨hw, hm⟩⟩
    obtain ⟨hb, hp, hr, heq⟩ :=
      crossing_transport_box φ hsrc hc hi hT b hQt hP hR
    refine ⟨φ.symm '' Q, φ.symm '' P, φ.symm '' R, hb, hp, hr,
      ⟨φ q, hzQ, φ.left_inv hq.1⟩, ?_, ε, ?_⟩
    · rintro y ⟨w, hw, rfl⟩
      exact (hQU hw).2
    · rintro y ⟨w, hw, rfl⟩ hwS
      change s (φ (φ.symm w)) = ε * boxSign (φ.symm '' P) (φ.symm w)
      rw [φ.right_inv (hQt hw), heq w hw]
      exact hsign w hw (fun hwT => hwS ((hT w (hQt hw)).mp hwT))

end FreeBoundaryYau
