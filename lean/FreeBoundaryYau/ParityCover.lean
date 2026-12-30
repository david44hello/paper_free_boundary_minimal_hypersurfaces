-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.OrientedRatio
public import FreeBoundaryYau.CrossingRatio
public import FreeBoundaryYau.TouchBox
public import FreeBoundaryYau.SignCover
public import FreeBoundaryYau.FiniteCover

/-!
# The parity cover of a finite family of walls

A topological part of Lemma 2.4: a covering space with `2 ^ k` sheets for `k` walls, on which every wall has a global sign that
changes exactly across it and a continuous unit normal.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold Metric Module
open scoped ContDiff

noncomputable section

namespace FreeBoundaryYau

universe u

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- In the preferred chart at `x` a tangent vector at `x` is itself. -/
theorem chartVec_self (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) : chartVec x x v = v :=
  congrArg (fun L => L v) (mfderiv_extChartAt_self (I := 𝓡∂ (n + 1)) (x := x))

/-- A constant multiple of a continuous vector field along a map is continuous. -/
theorem continuousWithinAt_smul_field {X : Type*} [TopologicalSpace X] {f : X → M}
    {v : ∀ w, TangentSpace (𝓡∂ (n + 1)) (f w)} {D : Set X} {w₀ : X} (c : ℝ)
    (h : ContinuousWithinAt (fun w => (⟨f w, v w⟩ : TangentBundle (𝓡∂ (n + 1)) M)) D w₀) :
    ContinuousWithinAt (fun w => (⟨f w, c • v w⟩ : TangentBundle (𝓡∂ (n + 1)) M)) D w₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at h ⊢
  refine ⟨h.1, ?_⟩
  let t := trivializationAt (Euc (n + 1)) (TangentSpace (𝓡∂ (n + 1)) : M → Type _) (f w₀)
  have hbase : t.baseSet ∈ 𝓝 (f w₀) := t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
  have h1 : ∀ᶠ w in 𝓝[D] w₀, (t (⟨f w, c • v w⟩ : TangentBundle (𝓡∂ (n + 1)) M)).2 =
      c • (t (⟨f w, v w⟩ : TangentBundle (𝓡∂ (n + 1)) M)).2 := by
    filter_upwards [h.1.eventually hbase] with w hw
    exact (t.linear ℝ hw).map_smul c (v w)
  have h2 : (t (⟨f w₀, c • v w₀⟩ : TangentBundle (𝓡∂ (n + 1)) M)).2 =
      c • (t (⟨f w₀, v w₀⟩ : TangentBundle (𝓡∂ (n + 1)) M)).2 :=
    (t.linear ℝ (mem_baseSet_trivializationAt _ _ _)).map_smul c (v w₀)
  exact ContinuousWithinAt.congr_of_eventuallyEq (Filter.Tendsto.const_smul h.2.tendsto c) h1 h2

variable [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc (n + 1))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)]
  [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold (𝓡∂ (n + 1)) M] [MeasurableSpace M] [BorelSpace M] in
/-- At every regular point the tangent plane has dimension `n`. -/
theorem finrank_tangentPlane_of_reg [NeZero n] {S : Set M} {y : M} (hy : y ∈ reg n S) :
    finrank ℝ (tangentPlane n S y) = n := by
  rcases hy with hy | hy
  · exact finrank_tangentPlane hy
  · haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) y) :=
      inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
    obtain ⟨hyS, hsheet, V, ν, -, hyV, hν, -⟩ := id hy
    have h1 := hsheet.le_finrank_tangentPlane
    have h2 : finrank ℝ (TangentSpace (𝓡∂ (n + 1)) y) = n + 1 := finrank_tangentSpace y
    refine le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne ((Submodule.finrank_le _).trans h2.le) fun h3 => ?_)) h1
    have h4 : tangentPlane n S y = ⊤ := Submodule.eq_top_of_finrank_eq (h3.trans h2.symm)
    have h5 := hν.normal y ⟨hyS, hyV⟩ (ν y) (by rw [h4]; exact Submodule.mem_top)
    rw [real_inner_self_eq_norm_sq, hν.norm_eq y ⟨hyS, hyV⟩] at h5
    norm_num at h5

/-- The interior points outside finitely many hypersurfaces are dense. -/
theorem neBot_nhdsWithin_compl_family [NeZero n] {k : ℕ} {S : Fin k → Set M} (hS : ∀ i, IsWall n (S i)) (y : M) :
    (𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i, q ∉ S i}] y).NeBot := by
  have hint : IsOpen ((𝓡∂ (n + 1)).boundary M)ᶜ :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  have h0 : Dense ((𝓡∂ (n + 1)).boundary M)ᶜ := fun y => by
    have h1 := neBot_nhdsWithin_compl (n := n) (S := (∅ : Set M)) isClosed_empty (by simp [sing]) y
    refine mem_closure_iff_nhdsWithin_neBot.2 (h1.mono (nhdsWithin_mono _ fun q hq => hq.1))
  have key : ∀ F : Finset (Fin k), Dense {q : M | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i ∈ F, q ∉ S i} ∧
      IsOpen {q : M | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i ∈ F, q ∉ S i} := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have h1 : {q : M | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i ∈ (∅ : Finset (Fin k)), q ∉ S i} =
          ((𝓡∂ (n + 1)).boundary M)ᶜ := by ext q; simp
      rw [h1]
      exact ⟨h0, hint⟩
    | insert j F _ ih =>
      have h1 : {q : M | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i ∈ insert j F, q ∉ S i} =
          {q : M | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i ∈ F, q ∉ S i} ∩ (S j)ᶜ := by
        ext q
        simp only [mem_ofPred_eq, Finset.forall_mem_insert, mem_inter_iff, mem_compl_iff]
        tauto
      have h2 : Dense (S j)ᶜ := fun y =>
        mem_closure_iff_nhdsWithin_neBot.2 ((neBot_nhdsWithin_compl (hS j).isClosed (hS j).null_sing_pred y).mono
          (nhdsWithin_mono _ fun q hq => hq.2))
      rw [h1]
      exact ⟨ih.1.inter_of_isOpen_right h2 (hS j).isClosed.isOpen_compl, ih.2.inter (hS j).isClosed.isOpen_compl⟩
  have h1 := (key Finset.univ).1 y
  simp only [Finset.mem_univ, true_implies] at h1
  exact mem_closure_iff_nhdsWithin_neBot.1 h1

/-- **The parity cover** (a topological part of Lemma 2.4).  For finitely many disjoint walls `S i` there are a covering space `p : N → M`
with `2 ^ k` sheets and signs `τ u i` for `u ∈ N` with the following properties.
* `N` is a Hausdorff space, and compact if `M` is.  If `M` is compact and connected, each connected component of `N` is itself a covering
  space of `M`.
* Over the interior points of `M` outside all walls the signs are locally constant, and they number the sheets.  So every connected open
  set of such points lifts to `N`.  At the other points of `N` the values of `τ` mean nothing.
* Near a point of the regular part of `S i` in the interior of `M`, and near a point of its regular boundary, the complement of `S i` consists
  of two connected sides, and `τ · i` is `1` over the interior points of one of them and `-1` over those of the other.
* Near a touching point in the regular part there is a connected side whose closure contains all points of `S i` nearby.  `τ · i` has one
  value over its interior points and the opposite value over those of the rest, the pinched side, which can be empty.
* The lifted regular part of `S i` has a continuous unit normal `ν`, which points over interior points to the side `τ · i = 1`.
* The points of `N` over the regular part of `S i` correspond to the pairs of a unit normal of `S i` and of `k - 1` further signs `θ`, which
  are locally constant over `S i`.  So they correspond to `2 ^ (k - 1)` copies of the normal double cover. -/
theorem exists_parity_cover [NeZero n] {k : ℕ} {S : Fin k → Set M} (hS : ∀ i, IsWall n (S i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (p : N → M) (τ : N → Fin k → ℤˣ), IsCoveringMap p ∧
      T2Space N ∧ (CompactSpace M → CompactSpace N) ∧
      (CompactSpace M → ConnectedSpace M → ∀ u₀, IsCoveringMap (fun u : connectedComponent u₀ => p u) ∧
        ∀ y, ∃ u ∈ connectedComponent u₀, p u = y) ∧
      (∀ y, Nat.card (p ⁻¹' {y}) = 2 ^ k) ∧
      (∀ u, p u ∉ (𝓡∂ (n + 1)).boundary M → (∀ i, p u ∉ S i) → ∀ᶠ w in 𝓝 u, τ w = τ u) ∧
      (∀ y, y ∉ (𝓡∂ (n + 1)).boundary M → (∀ i, y ∉ S i) → ∀ ε, ∃! u, p u = y ∧ τ u = ε) ∧
      (∀ i u, p u ∈ reg n (S i) → (p u ∈ (𝓡∂ (n + 1)).boundary M → p u ∈ regBoundary n (S i)) → ∃ U ∈ 𝓝 u, ∃ P R : Set M,
        IsOpen P ∧ IsOpen R ∧ IsPreconnected P ∧ IsPreconnected R ∧ Disjoint P R ∧ p u ∈ closure P ∧ p u ∈ closure R ∧
        P ∪ R ∈ 𝓝[(S i)ᶜ] (p u) ∧
        ∀ w ∈ U, p w ∉ (𝓡∂ (n + 1)).boundary M → (∀ j, p w ∉ S j) → (p w ∈ P → τ w i = 1) ∧ (p w ∈ R → τ w i = -1)) ∧
      (∀ i u, p u ∈ regInterior n (S i) → p u ∈ (𝓡∂ (n + 1)).boundary M → ∃ U ∈ 𝓝 u, ∃ P R : Set M,
        IsOpen P ∧ IsOpen R ∧ IsPreconnected P ∧ Disjoint P R ∧ (∀ᶠ y in 𝓝[S i] (p u), y ∈ closure P) ∧
        P ∪ R ∈ 𝓝[(S i)ᶜ] (p u) ∧ ∃ δ : ℤˣ,
        ∀ w ∈ U, p w ∉ (𝓡∂ (n + 1)).boundary M → (∀ j, p w ∉ S j) → (p w ∈ P → τ w i = δ) ∧ (p w ∈ R → τ w i = -δ)) ∧
      ∀ i, ∃ (ν : ∀ u : N, TangentSpace (𝓡∂ (n + 1)) (p u)) (θ : N → Fin k → ℤˣ),
        ContinuousOn (fun u => (⟨p u, ν u⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (p ⁻¹' reg n (S i)) ∧
        (∀ u, p u ∈ reg n (S i) → ‖ν u‖ = 1 ∧ ∀ v ∈ tangentPlane n (S i) (p u), inner ℝ (ν u) v = 0) ∧
        (∀ u, p u ∉ (𝓡∂ (n + 1)).boundary M → p u ∈ reg n (S i) → ∀ δ : ℤˣ, ∃ U ∈ 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ U,
          p w = (extChartAt (𝓡∂ (n + 1)) (p u)).symm (extChartAt (𝓡∂ (n + 1)) (p u) (p u) +
            t • (((δ : ℤ) : ℝ) • (show Euc (n + 1) from ν u))) → τ w i = δ) ∧
        (∀ u, p u ∈ S i → ∀ᶠ w in 𝓝 u, ∀ j, j ≠ i → θ w j = θ u j) ∧
        ∀ y ∈ reg n (S i), ∀ v : TangentSpace (𝓡∂ (n + 1)) y, ‖v‖ = 1 → (∀ w ∈ tangentPlane n (S i) y, inner ℝ v w = 0) →
          ∀ c : Fin k → ℤˣ, ∃! u, (⟨p u, ν u⟩ : TangentBundle (𝓡∂ (n + 1)) M) = ⟨y, v⟩ ∧ ∀ j, j ≠ i → θ u j = c j := by
  classical
  have hint : IsOpen ((𝓡∂ (n + 1)).boundary M)ᶜ :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
  -- the signs in the charts
  choose r s hs using fun (i : Fin k) (x : M) => exists_isChartSign (hS i).isClosed (hS i).null_sing_pred x
  have hcs := fun i x => (hs i x).isCrossingSign
  let W : M → Set M := fun x => ⋂ i, chartBall (n := n) x (r i x)
  have hWo : ∀ x, IsOpen (W x) := fun x => isOpen_iInter_of_finite fun i => (hcs i x).isOpen
  have hxW : ∀ x, x ∈ W x := fun x => mem_iInter.2 fun i => ⟨mem_extChartAt_source x, mem_ball_self (hs i x).pos⟩
  have hWi : ∀ {x y : M} (i : Fin k), y ∈ W x → y ∈ chartBall (n := n) x (r i x) := fun i hy => mem_iInter.1 hy i
  let σ : M → M → Fin k → ℤˣ := fun x q i => s i x (extChartAt (𝓡∂ (n + 1)) x q)
  let Ω : Set M := {q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ i, q ∉ S i}
  have hΩ : ∀ y, (𝓝[Ω] y).NeBot := neBot_nhdsWithin_compl_family hS
  have hΩo : IsOpen Ω := by
    have h1 : Ω = ((𝓡∂ (n + 1)).boundary M)ᶜ ∩ ⋂ i, (S i)ᶜ := by
      ext q
      simp [Ω]
    rw [h1]
    exact hint.inter (isOpen_iInter_of_finite fun i => (hS i).isClosed.isOpen_compl)
  have hΩi : ∀ i y, 𝓝[Ω] y ≤ 𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S i}] y := fun i y =>
    nhdsWithin_mono _ fun q hq => ⟨hq.1, hq.2 i⟩
  -- two signs differ by a constant factor
  have hratio : ∀ i x x' y, y ∈ W x → y ∈ W x' → ∃ c : ℤˣ,
      ∀ᶠ q in 𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S i}] y, σ x q i = c * σ x' q i := fun i x x' y hy hy' =>
    (hcs i x).exists_ratio (hS i).isClosed (hS i).null_sing_pred (hcs i x') (hWi i hy) (hWi i hy')
  have hσ : ∀ x x' y, y ∈ W x → y ∈ W x' → ∃ c : Fin k → ℤˣ, ∀ᶠ q in 𝓝[Ω] y, σ x q = c * σ x' q := by
    intro x x' y hy hy'
    choose c hc using fun i => hratio i x x' y hy hy'
    refine ⟨c, ?_⟩
    filter_upwards [eventually_all.2 fun i => (hc i).filter_mono (hΩi i y)] with q hq
    exact funext hq
  obtain ⟨N, _, p, a, hcov, haloc, haex, hacomp⟩ := exists_sign_cover hΩ hWo hxW hσ
  let τ : N → Fin k → ℤˣ := fun u => a (p u) u * σ (p u) (p u)
  have hτ : ∀ x u, p u ∈ W x → p u ∈ Ω → τ u = a x u * σ x (p u) := fun x u hu huΩ =>
    (hacomp (p u) x u (hxW _) hu).self_of_nhdsWithin huΩ
  have hpc : Continuous p := hcov.continuous
  -- the signs of the other walls near a wall
  have hconst : ∀ j x y, y ∈ W x → y ∉ S j → ∃ c : ℤˣ,
      ∀ᶠ q in 𝓝[{q | q ∉ (𝓡∂ (n + 1)).boundary M ∧ q ∉ S j}] y, σ x q j = c := fun j x y hy hyS =>
    (hcs j x).exists_const (hS j).isClosed (hS j).null_sing_pred (hWi j hy) hyS
  choose! K hK using hconst
  have hKloc : ∀ j x y, y ∈ W x → y ∉ S j → ∀ᶠ y' in 𝓝 y, K j x y' = K j x y := by
    intro j x y hy hyS
    filter_upwards [(hWo x).mem_nhds hy, (hS j).isClosed.isOpen_compl.mem_nhds hyS,
      eventually_nhds_nhdsWithin.2 (hK j x y hy hyS)] with y' h1 h2 h3
    haveI := hΩ y'
    obtain ⟨q, h4, h5⟩ := (((hK j x y' h1 h2).and h3).filter_mono (hΩi j y')).exists
    rw [← h4, h5]
  let θ : N → Fin k → ℤˣ := fun u j => a (p u) u j * K j (p u) (p u)
  have hθ : ∀ x u j, p u ∈ W x → p u ∉ S j → θ u j = a x u j * K j x (p u) := by
    intro x u j hu huS
    haveI := hΩ (p u)
    obtain ⟨q, h1, h2, h3⟩ := ((hacomp (p u) x u (hxW _) hu).and
      (((hK j (p u) (p u) (hxW _) huS).filter_mono (hΩi j (p u))).and
        ((hK j x (p u) hu huS).filter_mono (hΩi j (p u))))).exists
    have h4 := congrFun h1 j
    rw [Pi.mul_apply, Pi.mul_apply, h2, h3] at h4
    exact h4
  -- the number of sheets
  have hbij : ∀ y, Function.Bijective fun u : p ⁻¹' {y} => a y u.1 := by
    intro y
    constructor
    · rintro ⟨u, hu⟩ ⟨u', hu'⟩ h
      exact Subtype.ext ((haex y y (hxW y) (a y u')).unique ⟨hu, h⟩ ⟨hu', rfl⟩)
    · intro g
      obtain ⟨u, ⟨hu, hg⟩, -⟩ := haex y y (hxW y) g
      exact ⟨⟨u, hu⟩, hg⟩
  have hfin : ∀ y, Finite (p ⁻¹' {y}) := fun y => Finite.of_injective _ (hbij y).1
  have hfne : ∀ y, (p ⁻¹' {y}).Nonempty := fun y => by
    obtain ⟨u, -⟩ := (hbij y).2 1
    exact ⟨u.1, u.2⟩
  refine ⟨N, inferInstance, p, τ, hcov, t2Space_of_isCoveringMap hcov, fun _ => compactSpace_of_isCoveringMap hcov hfin hfne,
    fun _ _ => ?_, fun y => ?_, fun u hub huS => ?_, fun y hyb hyS ε => ?_, fun i u hur hub => ?_,
    fun i u hui hub => ?_, fun i => ?_⟩
  · have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (n + 1)) M
    exact isCoveringMap_connectedComponent hcov hfin hfne
  · rw [Nat.card_congr (Equiv.ofBijective _ (hbij y))]
    simp
  · -- the signs are locally constant
    have huΩ : p u ∈ Ω := ⟨hub, huS⟩
    have h1 : ∀ᶠ y in 𝓝 (p u), ∀ i, σ (p u) y i = σ (p u) (p u) i := eventually_all.2 fun i =>
      (hcs i (p u)).const (p u) (hWi i (hxW _)) hub (huS i)
    filter_upwards [haloc (p u) u (hxW _), hpc.continuousAt.eventually h1,
      hpc.continuousAt.eventually ((hWo (p u)).mem_nhds (hxW _)), hpc.continuousAt.eventually (hΩo.mem_nhds huΩ)] with w h2 h3 h4 h5
    rw [hτ (p u) w h4 h5, hτ (p u) u (hxW _) huΩ, h2, funext h3]
  · -- they number the sheets
    have hyΩ : y ∈ Ω := ⟨hyb, hyS⟩
    obtain ⟨u, ⟨hu, hau⟩, huni⟩ := haex y y (hxW y) (ε * (σ y y)⁻¹)
    refine ⟨u, ⟨hu, ?_⟩, fun u' hu' => huni u' ⟨hu'.1, ?_⟩⟩
    · rw [hτ y u (by rw [hu]; exact hxW y) (by rw [hu]; exact hyΩ), hau, hu, inv_mul_cancel_right]
    · have h1 := hτ y u' (by rw [hu'.1]; exact hxW y) (by rw [hu'.1]; exact hyΩ)
      rw [hu'.2, hu'.1] at h1
      rw [h1, mul_inv_cancel_right]
  · -- the two sides
    have h1 : p u ∉ sing n (S i) := fun h => h.2 hur
    have huS : p u ∈ S i := reg_subset (n := n) (S i) hur
    obtain ⟨Q, P, R, hbox, hP, hR, huQ, hQN, ε, hε⟩ : ∃ Q P R, IsBox (S i) Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧
        p u ∈ Q ∧ Q ⊆ W (p u) ∧ ∃ ε : ℤˣ, ∀ y ∈ Q, y ∉ (𝓡∂ (n + 1)).boundary M → y ∉ S i →
          σ (p u) y i = ε * boxSign P y := by
      by_cases hb : p u ∈ (𝓡∂ (n + 1)).boundary M
      · exact (hcs i (p u)).change_edge (hWi i (hxW _)) (hub hb) ((hWo _).mem_nhds (hxW _))
      · obtain ⟨Q, P, R, h2, h3, h4, h5, h6, ε, h7⟩ := (hcs i (p u)).change (p u) (hWi i (hxW _)) hb huS h1 (W (p u))
          ((hWo _).mem_nhds (hxW _))
        exact ⟨Q, P, R, h2, h3, h4, h5, h6, ε, fun y hy _ hyS => h7 y hy hyS⟩
    have hU : p ⁻¹' Q ∩ {w | a (p u) w = a (p u) u} ∈ 𝓝 u :=
      inter_mem (hpc.continuousAt.preimage_mem_nhds (hbox.isOpen.mem_nhds huQ)) (haloc (p u) u (hxW _))
    have hval : ∀ w ∈ p ⁻¹' Q ∩ {w | a (p u) w = a (p u) u}, p w ∉ (𝓡∂ (n + 1)).boundary M → (∀ j, p w ∉ S j) →
        τ w i = a (p u) u i * (ε * boxSign P (p w)) := by
      rintro w ⟨hwQ, hwa : a (p u) w = a (p u) u⟩ hwb hwS
      rw [hτ (p u) w (hQN hwQ) ⟨hwb, hwS⟩, hwa, Pi.mul_apply]
      exact congrArg _ (hε _ hwQ hwb (hwS i))
    have hPR : P ∪ R ∈ 𝓝[(S i)ᶜ] (p u) := by
      rw [hbox.union]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hbox.isOpen.mem_nhds huQ)] with q h2 h3
      exact ⟨h3, h2⟩
    have hPs : ∀ y ∈ P, boxSign P y = 1 := fun y hy => if_pos hy
    have hRs : ∀ y ∈ R, boxSign P y = -1 := fun y hy => if_neg fun h => disjoint_left.1 hbox.disjoint h hy
    rcases Int.units_eq_one_or (a (p u) u i * ε) with h2 | h2
    · refine ⟨_, hU, P, R, hbox.isOpen_left, hbox.isOpen_right, hP, hR, hbox.disjoint, hbox.mem_left _ ⟨huQ, huS⟩,
        hbox.mem_right _ ⟨huQ, huS⟩, hPR, fun w hw hwb hwS => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
      · rw [hval w hw hwb hwS, ← mul_assoc, h2, hPs _ h3, one_mul]
      · rw [hval w hw hwb hwS, ← mul_assoc, h2, hRs _ h3, one_mul]
    · refine ⟨_, hU, R, P, hbox.isOpen_right, hbox.isOpen_left, hR, hP, hbox.disjoint.symm, hbox.mem_right _ ⟨huQ, huS⟩,
        hbox.mem_left _ ⟨huQ, huS⟩, by rw [union_comm]; exact hPR, fun w hw hwb hwS => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
      · rw [hval w hw hwb hwS, ← mul_assoc, h2, hRs _ h3]; simp
      · rw [hval w hw hwb hwS, ← mul_assoc, h2, hPs _ h3]; simp
  · -- the sides at a touching point
    have huS : p u ∈ S i := hui.1
    obtain ⟨Q, P, R, hQ, hPo, hRo, hP, hPR, hun, hcl, huQ, hQN, ε, hε⟩ :=
      (hcs i (p u)).change_touch (hWi i (hxW _)) hui hub ((hWo _).mem_nhds (hxW _))
    refine ⟨p ⁻¹' Q ∩ {w | a (p u) w = a (p u) u}, inter_mem (hpc.continuousAt.preimage_mem_nhds (hQ.mem_nhds huQ))
      (haloc (p u) u (hxW _)), P, R, hPo, hRo, hP, hPR, ?_, ?_, a (p u) u i * ε, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hQ.mem_nhds huQ)] with y h1 h2
      exact hcl y ⟨h2, h1⟩
    · rw [hun]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hQ.mem_nhds huQ)] with y h1 h2
      exact ⟨h2, h1⟩
    · rintro w ⟨hwQ, hwa : a (p u) w = a (p u) u⟩ hwb hwS
      have h1 : τ w i = a (p u) u i * (ε * boxSign P (p w)) := by
        rw [hτ (p u) w (hQN hwQ) ⟨hwb, hwS⟩, hwa, Pi.mul_apply]
        exact congrArg _ (hε _ hwQ hwb (hwS i))
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have h3 : boxSign P (p w) = 1 := if_pos h2
        rw [h1, h3, mul_one]
      · have h3 : boxSign P (p w) = -1 := if_neg fun h4 => disjoint_left.1 hPR h4 h2
        rw [h1, h3, mul_neg, mul_neg, mul_one]
  · -- the unit normal
    have hcover : ∀ x, ∀ q ∈ reg n (S i) ∩ chartBall (n := n) x (r i x), ∃ (V : Set M) (μ : Field n M),
        q ∈ V ∧ IsOriented (S i) x (s i x) V μ := by
      rintro x q ⟨hq | hq, h1, h2⟩
      · exact (hs i x).exists_oriented hq h1 h2
      · exact (hs i x).exists_oriented_edge hq h1 h2
    choose ν hνc hνn hνu using fun x => exists_glued_normal (hcover x)
    -- the normals of two charts
    have hchange : ∀ x u, p u ∈ W x → p u ∈ reg n (S i) →
        (((a (p u) u i : ℤˣ) : ℤ) : ℝ) • ν (p u) (p u) = (((a x u i : ℤˣ) : ℤ) : ℝ) • ν x (p u) := by
      intro x u hu hur
      obtain ⟨V, μ, hV, hμ⟩ := hcover (p u) (p u) ⟨hur, hWi i (hxW _)⟩
      obtain ⟨V', μ', hV', hμ'⟩ := hcover x (p u) ⟨hur, hWi i hu⟩
      obtain ⟨c, hc⟩ := hratio i (p u) x (p u) (hxW _) hu
      rw [hνu (p u) (p u) ⟨hur, hWi i (hxW _)⟩ V μ hV hμ, hνu x (p u) ⟨hur, hWi i hu⟩ V' μ' hV' hμ',
        hμ.eq_smul hμ' (reg_subset (n := n) (S i) hur) hV hV' hc, smul_smul]
      have h1 : a (p u) u i * c = a x u i := by
        haveI := hΩ (p u)
        obtain ⟨q, h2, h3⟩ := ((hacomp (p u) x u (hxW _) hu).and (hc.filter_mono (hΩi i (p u)))).exists
        have h4 := congrFun h2 i
        rw [Pi.mul_apply, Pi.mul_apply, h3, ← mul_assoc] at h4
        exact mul_right_cancel h4
      rw [← h1]
      push_cast
      rfl
    refine ⟨fun u => (((a (p u) u i : ℤˣ) : ℤ) : ℝ) • ν (p u) (p u), θ, fun u hu => ?_, fun u hu => ?_, fun u hub hu δ => ?_,
      fun u hu => ?_, fun y hy v hv hvperp c => ?_⟩
    · have h1 : ContinuousWithinAt (fun w => (⟨p w, ν (p u) (p w)⟩ : TangentBundle (𝓡∂ (n + 1)) M))
          (p ⁻¹' reg n (S i)) u := by
        have h2 : ContinuousWithinAt (fun y => (⟨y, ν (p u) y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (reg n (S i)) (p u) :=
          (hνc (p u) (p u) ⟨hu, hWi i (hxW _)⟩).mono_of_mem_nhdsWithin
            (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hcs i (p u)).isOpen.mem_nhds (hWi i (hxW _)))))
        exact ContinuousWithinAt.comp (g := fun y => (⟨y, ν (p u) y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) (f := p) h2
          hpc.continuousWithinAt fun w hw => hw
      refine (continuousWithinAt_smul_field (((a (p u) u i : ℤˣ) : ℤ) : ℝ) h1).congr_of_eventuallyEq ?_ rfl
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (haloc (p u) u (hxW _)),
        mem_nhdsWithin_of_mem_nhds (hpc.continuousAt.eventually ((hWo (p u)).mem_nhds (hxW _)))] with w h2 h3 h4
      rw [hchange (p u) w h4 h2, h3]
    · obtain ⟨h1, h2⟩ := hνn (p u) (p u) ⟨hu, hWi i (hxW _)⟩
      constructor
      · rw [norm_smul, h1]
        rcases Int.units_eq_one_or (a (p u) u i) with h3 | h3 <;> simp [h3]
      · intro v hv
        rw [inner_smul_left, h2 v hv, mul_zero]
    · -- the normal points to the side where the sign is one
      obtain ⟨V, μ, hV, hμ⟩ := hcover (p u) (p u) ⟨hu, hWi i (hxW _)⟩
      have huS : p u ∈ S i := reg_subset (n := n) (S i) hu
      have hui : p u ∈ regInterior n (S i) := hu.resolve_right fun h => by
        obtain ⟨F, B, V', -, h0, -, hF0, -, -, -, -, h1⟩ := h.2.1
        exact hub (by rw [← hF0]; exact h1 0 h0 rfl)
      have hsrc : p u ∈ (extChartAt (𝓡∂ (n + 1)) (p u)).source := mem_extChartAt_source (p u)
      have hz0 : 0 < (extChartAt (𝓡∂ (n + 1)) (p u) (p u)) 0 :=
        lt_of_le_of_ne (extChartAt_zero_nonneg hsrc) fun h => hub ((mem_boundary_iff hsrc).2 h.symm)
      obtain ⟨h1, h2⟩ := hνn (p u) (p u) ⟨hu, hWi i (hxW _)⟩
      have hside := hμ.side (p u) ⟨huS, hV⟩ (Or.inl hub)
      rw [← hνu (p u) (p u) ⟨hu, hWi i (hxW _)⟩ V μ hV hμ] at hside
      -- the direction in terms of the normal of the chart
      obtain ⟨d, hd, hdn, hdp, hds⟩ : ∃ d : TangentSpace (𝓡∂ (n + 1)) (p u),
          ((δ : ℤ) : ℝ) • ((((a (p u) u i : ℤˣ) : ℤ) : ℝ) • ν (p u) (p u)) = d ∧ ‖d‖ = 1 ∧
            (∀ w ∈ tangentPlane n (S i) (p u), inner ℝ d w = 0) ∧ Points (p u) (s i (p u)) (p u) d (δ * a (p u) u i) := by
        rw [smul_smul, ← Int.cast_mul, ← Units.val_mul]
        rcases Int.units_eq_one_or (δ * a (p u) u i) with h3 | h3 <;> rw [h3]
        · exact ⟨ν (p u) (p u), by simp, h1, h2, hside.1 (Or.inl hz0)⟩
        · exact ⟨-ν (p u) (p u), by simp, by rw [norm_neg, h1], fun w hw => by rw [inner_neg_left, h2 w hw, neg_zero],
            hside.2 (Or.inl hz0)⟩
      have hline := Inside.eventually_line (d := d) hsrc (Or.inl hz0)
      have hs1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), s i (p u) (extChartAt (𝓡∂ (n + 1)) (p u) (p u) + t • chartVec (p u) (p u) d) =
          δ * a (p u) u i :=
        (tendsto_id.prodMk (tendsto_const_nhds (x := chartVec (p u) (p u) d))).eventually hds
      have hU : ∀ᶠ w in 𝓝 u, a (p u) w = a (p u) u ∧ p w ∈ W (p u) ∧ p w ∉ (𝓡∂ (n + 1)).boundary M ∧ ∀ j, j ≠ i → p w ∉ S j := by
        have h3 : ∀ᶠ y in 𝓝 (p u), ∀ j, j ≠ i → y ∉ S j := eventually_all.2 fun j => by
          by_cases hj : j = i
          · exact Eventually.of_forall fun w h => absurd hj h
          · filter_upwards [(hS j).isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 (hdisj j i hj) h huS] with w hw _
            exact hw
        filter_upwards [haloc (p u) u (hxW _), hpc.continuousAt.eventually ((hWo (p u)).mem_nhds (hxW _)),
          hpc.continuousAt.eventually (hint.mem_nhds hub), hpc.continuousAt.eventually h3] with w h4 h5 h6 h7
        exact ⟨h4, h5, h6, h7⟩
      refine ⟨_, hU, ?_⟩
      filter_upwards [hline, hs1, eventually_line_not_mem hsrc hui hdn hdp] with t h3 h4 h5 w hw hpw
      obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
      have h6 : extChartAt (𝓡∂ (n + 1)) (p u) (p u) + t • (((δ : ℤ) : ℝ) •
          (show Euc (n + 1) from (((a (p u) u i : ℤˣ) : ℤ) : ℝ) • ν (p u) (p u))) =
          extChartAt (𝓡∂ (n + 1)) (p u) (p u) + t • chartVec (p u) (p u) d := by
        rw [chartVec_self, ← hd]
        rfl
      have h7 : p w = chartInv (p u) (extChartAt (𝓡∂ (n + 1)) (p u) (p u) + t • chartVec (p u) (p u) d) := by
        rw [← h6]
        exact hpw
      have hwΩ : p w ∈ Ω := by
        refine ⟨hw3, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          intro h8
          rw [h7] at h8
          exact h5 ⟨h3.2, h8⟩
        · exact hw4 j hj
      have h8 : extChartAt (𝓡∂ (n + 1)) (p u) (p w) = extChartAt (𝓡∂ (n + 1)) (p u) (p u) + t • chartVec (p u) (p u) d := by
        rw [h7]
        exact (extChartAt (𝓡∂ (n + 1)) (p u)).right_inv h3.2
      rw [hτ (p u) w hw2 hwΩ, hw1, Pi.mul_apply]
      change a (p u) u i * s i (p u) (extChartAt (𝓡∂ (n + 1)) (p u) (p w)) = δ
      rw [h8, h4, mul_comm δ, ← mul_assoc, Int.units_mul_self, one_mul]
    · -- the other signs are constant near the wall
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun w h => absurd hj h
      have huS : p u ∉ S j := fun h => disjoint_left.1 (hdisj j i hj) h hu
      filter_upwards [haloc (p u) u (hxW _), hpc.continuousAt.eventually (hKloc j (p u) (p u) (hxW _) huS),
        hpc.continuousAt.eventually ((hWo (p u)).mem_nhds (hxW _)),
        hpc.continuousAt.eventually ((hS j).isClosed.isOpen_compl.mem_nhds huS)] with w h1 h2 h3 h4 _
      rw [hθ (p u) w j h3 h4, hθ (p u) u j (hxW _) huS, h1, h2]
    · -- a unit normal and the other signs determine the point
      obtain ⟨h1, h2⟩ := hνn y y ⟨hy, hWi i (hxW _)⟩
      haveI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) y) :=
        inferInstanceAs (FiniteDimensional ℝ (Euc (n + 1)))
      have hd1 : finrank ℝ (TangentSpace (𝓡∂ (n + 1)) y) = n + 1 := finrank_tangentSpace y
      have hd2 : finrank ℝ (tangentPlane n (S i) y) = n := finrank_tangentPlane_of_reg hy
      obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, v = ((ε : ℤ) : ℝ) • ν y y := by
        rcases eq_or_eq_neg_of_normal (V := TangentSpace (𝓡∂ (n + 1)) y) (P := tangentPlane n (S i) y) hd1 hd2 (ν := ν y y)
          (μ := v) h1 hv h2 hvperp with h3 | h3
        · exact ⟨1, by rw [h3]; simp⟩
        · exact ⟨-1, by rw [h3]; simp⟩
      have hne : ν y y ≠ 0 := fun h3 => by
        rw [h3, norm_zero] at h1
        exact zero_ne_one h1
      have hySj : ∀ j, j ≠ i → y ∉ S j := fun j hj h =>
        disjoint_left.1 (hdisj j i hj) h (reg_subset (n := n) (S i) hy)
      obtain ⟨u, ⟨hu, hau⟩, huni⟩ := haex y y (hxW y)
        (Function.update (fun j => c j * (K j y y)⁻¹) i ε)
      subst hu
      refine ⟨u, ⟨?_, fun j hj => ?_⟩, fun w hw => huni w ?_⟩
      · beta_reduce
        rw [hε, hau, Function.update_self]
      · rw [hθ (p u) u j (hxW _) (hySj j hj), hau, Function.update_of_ne hj, inv_mul_cancel_right]
      · obtain ⟨hw1, hw2⟩ := hw
        beta_reduce at hw1
        have hpw : p w = p u := congrArg Bundle.TotalSpace.proj hw1
        have hwW : p w ∈ W (p u) := by rw [hpw]; exact hxW _
        refine ⟨hpw, funext fun j => ?_⟩
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          have key : ∀ z, z = p u → ∀ e : ℤˣ,
              (⟨z, ((e : ℤ) : ℝ) • ν (p u) z⟩ : TangentBundle (𝓡∂ (n + 1)) M) = ⟨p u, v⟩ →
                ((e : ℤ) : ℝ) • ν (p u) (p u) = v := by
            rintro _ rfl e h
            exact Bundle.TotalSpace.mk_inj.1 h
          have h3 := hchange (p u) w hwW (by rw [hpw]; exact hy)
          rw [h3] at hw1
          have h4 := key _ hpw _ hw1
          rw [hε] at h4
          have h5 := smul_left_injective ℝ hne h4
          exact Units.ext (by exact_mod_cast h5)
        · rw [Function.update_of_ne hj]
          have h3 := hθ (p u) w j hwW (by rw [hpw]; exact hySj j hj)
          rw [hw2 j hj, hpw] at h3
          rw [h3, mul_inv_cancel_right]

end FreeBoundaryYau
