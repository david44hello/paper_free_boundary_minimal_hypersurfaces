-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Abel

/-!
# Ordered sheets over the complement of a small set

Step 3 of the proof of Theorem 3.3: away from the singular projection a confined hypersurface that is
locally a graph is a finite union of ordered graphs, and the base stays path connected.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped MeasureTheory Topology

namespace FreeBoundaryYau

private theorem sheet_chart {B : Type*} [TopologicalSpace B]
    {E : Set (B × ℝ)}
    (hloc : IsLocalHomeomorph fun p : E => p.1.1)
    {y : B} {t : ℝ} (ht : (y, t) ∈ E) :
    ∃ (U : Set ℝ) (s : B → ℝ), IsOpen U ∧ t ∈ U ∧
      ContinuousAt s y ∧ s y = t ∧
      ∀ᶠ z in 𝓝 y, (z, s z) ∈ E ∧
        ∀ w ∈ U, (z, w) ∈ E → w = s z := by
  let x : E := ⟨(y, t), ht⟩
  obtain ⟨e, hx, he⟩ := hloc x
  have heq : ∀ p ∈ e.source, p.1.1 = e p := by
    intro p hp
    first
    | exact congrFun he p
    | exact (congrFun he p).symm
    | exact he hp
    | exact (he hp).symm
    | exact he p hp
    | exact (he p hp).symm
  have hxy : e x = y := (heq x hx).symm
  have hy : y ∈ e.target := by
    simpa only [hxy] using e.map_source hx
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.mp e.open_source
  have hxW : (y, t) ∈ W := by
    change x ∈ Subtype.val ⁻¹' W
    rw [hWe]
    exact hx
  obtain ⟨V, hV, A, hA, hVA⟩ :=
    mem_nhds_prod_iff.mp (hW.mem_nhds hxW)
  obtain ⟨U, hUA, hU, htU⟩ := mem_nhds_iff.mp hA
  let s : B → ℝ := fun z => (e.symm z).1.2
  have hc : Continuous (fun p : E => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hcs : ContinuousAt s y :=
    hc.continuousAt.comp (e.symm.continuousAt hy)
  have hsy : s y = t := by
    have hinv : e.symm y = x := by
      rw [← hxy, e.left_inv hx]
    exact congrArg (fun p : E => p.1.2) hinv
  refine ⟨U, s, hU, htU, hcs, hsy, ?_⟩
  filter_upwards [hV, e.open_target.mem_nhds hy] with z hz hz'
  have hproj : (e.symm z).1.1 = z :=
    (heq _ (e.map_target hz')).trans (e.right_inv hz')
  constructor
  · have hmem : ((e.symm z).1.1, (e.symm z).1.2) ∈ E :=
      (e.symm z).2
    rw [hproj] at hmem
    exact hmem
  · intro w hw hzw
    let p : E := ⟨(z, w), hzw⟩
    have hp : p ∈ e.source := by
      rw [← hWe]
      exact hVA ⟨hz, hUA hw⟩
    have hep : e p = z := (heq p hp).symm
    have hpz : p = e.symm z := by
      rw [← hep, e.left_inv hp]
    exact congrArg (fun q : E => q.1.2) hpz

private theorem sheet_fiber_finite {B : Type*} [TopologicalSpace B]
    {a b : ℝ} {E : Set (B × ℝ)} (hE : IsClosed E)
    (hconf : ∀ p ∈ E, p.2 ∈ Icc a b)
    (hloc : IsLocalHomeomorph fun p : E => p.1.1) (y : B) :
    {t : ℝ | (y, t) ∈ E}.Finite := by
  classical
  let F : Set ℝ := {t | (y, t) ∈ E}
  have hclosed : IsClosed F :=
    hE.preimage (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact F :=
    isCompact_Icc.of_isClosed_subset hclosed (fun t ht => hconf (y, t) ht)
  have hdiscrete : ∀ t : F, ∃ U : Set ℝ, IsOpen U ∧ t.1 ∈ U ∧
      ∀ w ∈ F, w ∈ U → w = t.1 := by
    intro t
    obtain ⟨U, s, hU, htU, _, hsy, hs⟩ :=
      sheet_chart hloc (show (y, t.1) ∈ E from t.2)
    refine ⟨U, hU, htU, ?_⟩
    intro w hw hwU
    exact (hs.self_of_nhds.2 w hwU hw).trans hsy
  choose U hU htU huniq using hdiscrete
  have hcover : F ⊆ ⋃ t : F, U t := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, htU ⟨t, ht⟩⟩
  obtain ⟨T, hT⟩ := hcompact.elim_finite_subcover U hU hcover
  change F.Finite
  refine (T.finite_toSet.image (fun t : F => t.1)).subset ?_
  intro w hw
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hT hw)
  obtain ⟨htT, hwt⟩ := mem_iUnion.mp ht
  exact ⟨t, htT, (huniq t w hw hwt).symm⟩

private theorem sheet_fiber_sorted {B : Type*} [TopologicalSpace B]
    {a b : ℝ} {E : Set (B × ℝ)} (hE : IsClosed E)
    (hconf : ∀ p ∈ E, p.2 ∈ Icc a b)
    (hloc : IsLocalHomeomorph fun p : E => p.1.1) (y : B) :
    ∃ (n : ℕ) (v : Fin n → ℝ), StrictMono v ∧
      ∀ t, (y, t) ∈ E ↔ ∃ i, v i = t := by
  classical
  have hf := sheet_fiber_finite hE hconf hloc y
  let S := hf.toFinset
  refine ⟨S.card, S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).strictMono, ?_⟩
  intro t
  change t ∈ {w : ℝ | (y, w) ∈ E} ↔ t ∈ range (S.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact hf.mem_toFinset.symm

private theorem sheet_no_extra {B : Type*} [TopologicalSpace B]
    {a b : ℝ} {E : Set (B × ℝ)} (hE : IsClosed E)
    (hconf : ∀ p ∈ E, p.2 ∈ Icc a b)
    {y : B} {U : Set ℝ} (hU : IsOpen U)
    (hcover : ∀ t, (y, t) ∈ E → t ∈ U) :
    ∀ᶠ z in 𝓝 y, ∀ t, (z, t) ∈ E → t ∈ U := by
  letI : CompactSpace (Icc a b) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let T : Set (B × Icc a b) :=
    (fun p : B × Icc a b => (p.1, (p.2 : ℝ))) ⁻¹' E ∩
      (fun p : B × Icc a b => (p.2 : ℝ)) ⁻¹' Uᶜ
  have hc : Continuous (fun p : B × Icc a b => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hT : IsClosed T :=
    (hE.preimage (continuous_fst.prodMk hc)).inter
      (hU.isClosed_compl.preimage hc)
  have hclosed : IsClosed (Prod.fst '' T) :=
    isClosedMap_fst_of_compactSpace T hT
  have hy : y ∈ (Prod.fst '' T)ᶜ := by
    rintro ⟨⟨z, t⟩, hp, hzy⟩
    change z = y at hzy
    subst z
    exact hp.2 (hcover t.1 hp.1)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hy] with z hz
  intro t ht
  by_contra htu
  exact hz ⟨(z, ⟨t, hconf (z, t) ht⟩), ⟨ht, htu⟩, rfl⟩

private theorem sheet_sorted_near {B : Type*} [TopologicalSpace B]
    {a b : ℝ} {E : Set (B × ℝ)} (hE : IsClosed E)
    (hconf : ∀ p ∈ E, p.2 ∈ Icc a b)
    (hloc : IsLocalHomeomorph fun p : E => p.1.1)
    (y : B) {n : ℕ} (v : Fin n → ℝ) (hv : StrictMono v)
    (hve : ∀ t, (y, t) ∈ E ↔ ∃ i, v i = t) :
    ∃ s : Fin n → B → ℝ, (∀ i, ContinuousAt (s i) y) ∧
      ∀ᶠ z in 𝓝 y, StrictMono (fun i => s i z) ∧
        ∀ t, (z, t) ∈ E ↔ ∃ i, s i z = t := by
  classical
  have hcharts := fun i : Fin n =>
    sheet_chart hloc ((hve (v i)).mpr ⟨i, rfl⟩)
  choose U s hU hvU hc hs hnear using hcharts
  have hcover : ∀ t, (y, t) ∈ E → t ∈ ⋃ i, U i := by
    intro t ht
    obtain ⟨i, rfl⟩ := (hve t).mp ht
    exact mem_iUnion.mpr ⟨i, hvU i⟩
  have hcov := sheet_no_extra hE hconf (isOpen_iUnion hU) hcover
  have hall : ∀ᶠ z in 𝓝 y, ∀ i, (z, s i z) ∈ E ∧
      ∀ w ∈ U i, (z, w) ∈ E → w = s i z :=
    eventually_all.mpr hnear
  have hord : ∀ᶠ z in 𝓝 y, ∀ i j : Fin n, i < j → s i z < s j z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hlt : s i y < s j y := by
        rw [hs i, hs j]
        exact hv hij
      obtain ⟨r, hir, hrj⟩ := exists_between hlt
      filter_upwards [(hc i).tendsto.eventually (gt_mem_nhds hir),
        (hc j).tendsto.eventually (lt_mem_nhds hrj)] with z hzi hzj
      intro _
      exact lt_trans hzi hzj
    · exact Eventually.of_forall fun _ h => (hij h).elim
  refine ⟨s, hc, ?_⟩
  filter_upwards [hcov, hall, hord] with z hz hsz ho
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact ho i j hij
  · intro t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz t ht)
      exact ⟨i, ((hsz i).2 t hi ht).symm⟩
    · rintro ⟨i, rfl⟩
      exact (hsz i).1

private theorem sorted_reindex {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (h : ∀ i, ∃ j, v j = u i) :
    ∃ g : Fin m → Fin n, StrictMono g ∧ ∀ i, v (g i) = u i := by
  choose g hg using h
  refine ⟨g, ?_, hg⟩
  intro i j hij
  apply hv.lt_iff_lt.mp
  rw [hg i, hg j]
  exact hu hij

private theorem sorted_card {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (h : ∀ t, (∃ i, u i = t) ↔ ∃ j, v j = t) :
    m = n := by
  obtain ⟨f, hf, _⟩ :=
    sorted_reindex hu hv (fun i => (h _).mp ⟨i, rfl⟩)
  obtain ⟨g, hg, _⟩ :=
    sorted_reindex hv hu (fun j => (h _).mpr ⟨j, rfl⟩)
  apply Nat.le_antisymm
  · simpa using Fintype.card_le_of_injective f hf.injective
  · simpa using Fintype.card_le_of_injective g hg.injective

private theorem sorted_le {n : ℕ} {u v : Fin n → ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (h : ∀ i, ∃ j, v j = u i) (i : Fin n) :
    v i ≤ u i := by
  obtain ⟨g, hg, he⟩ := sorted_reindex hu hv h
  have hle : ∀ k : ℕ, ∀ j : Fin n, j.val < k → j ≤ g j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      exact (Nat.not_lt_zero _ hj).elim
    | succ k ih =>
      intro j hj
      apply le_of_not_gt
      intro hgj
      have hk : (g j).val < k :=
        Nat.lt_of_lt_of_le (show (g j).val < j.val from hgj)
          (Nat.le_of_lt_succ hj)
      exact (not_lt_of_ge (ih (g j) hk)) (hg hgj)
  rw [← he i]
  exact hv.monotone (hle n i i.isLt)

private theorem sorted_eq {n : ℕ} {u v : Fin n → ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (h : ∀ t, (∃ i, u i = t) ↔ ∃ j, v j = t) :
    u = v := by
  funext i
  exact le_antisymm
    (sorted_le hv hu (fun j => (h _).mpr ⟨j, rfl⟩) i)
    (sorted_le hu hv (fun j => (h _).mp ⟨j, rfl⟩) i)

private theorem sheet_count_constant {B : Type*} [TopologicalSpace B]
    [ConnectedSpace B] (n : B → ℕ)
    (hn : ∀ y, ∀ᶠ z in 𝓝 y, n z = n y) (y₀ : B) :
    ∀ y, n y = n y₀ := by
  let S := {y | n y = n y₀}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [hn y] with z hz
    exact hz.trans hy
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [hn y] with z hz
    exact fun h => hy (hz.symm.trans h)
  have hcl : IsClopen S := by
    constructor <;> assumption
  have hu : S = univ := hcl.eq_univ ⟨y₀, rfl⟩
  intro y
  change y ∈ S
  rw [hu]
  exact mem_univ _

/-- **Ordered sheets.**  A closed subset of `B × [a, b]` whose projection to the connected base `B` is
a local homeomorphism is a finite union of graphs `u 0 < u 1 < ...` of continuous functions. -/
theorem exists_ordered_sheets {B : Type*} [TopologicalSpace B] [T2Space B] [ConnectedSpace B]
    {a b : ℝ} {E : Set (B × ℝ)} (hne : E.Nonempty) (hE : IsClosed E)
    (hconf : ∀ p ∈ E, p.2 ∈ Icc a b) (hloc : IsLocalHomeomorph fun p : E => p.1.1) :
    ∃ (Q : ℕ) (u : Fin Q → B → ℝ), 0 < Q ∧ (∀ j, Continuous (u j)) ∧
      (∀ i j, i < j → ∀ y, u i y < u j y) ∧ E = {p | ∃ j, p.2 = u j p.1} := by
  classical
  obtain ⟨⟨y₀, t₀⟩, ht₀⟩ := hne
  choose n v hv hve using sheet_fiber_sorted hE hconf hloc
  have hnear : ∀ y, ∀ᶠ z in 𝓝 y, n z = n y := by
    intro y
    obtain ⟨s, _, hs⟩ :=
      sheet_sorted_near hE hconf hloc y (v y) (hv y) (hve y)
    filter_upwards [hs] with z hz
    exact sorted_card (hv z) hz.1 (fun t =>
      (hve z t).symm.trans (hz.2 t))
  have hn := sheet_count_constant n hnear y₀
  have hfixed : ∀ y, ∃ w : Fin (n y₀) → ℝ, StrictMono w ∧
      ∀ t, (y, t) ∈ E ↔ ∃ i, w i = t := by
    intro y
    rw [← hn y]
    exact ⟨v y, hv y, hve y⟩
  choose w hw hwe using hfixed
  refine ⟨n y₀, fun j y => w y j, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, _⟩ := (hwe y₀ t₀).mp ht₀
    exact Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  · intro j
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨s, hc, hs⟩ :=
      sheet_sorted_near hE hconf hloc y (w y) (hw y) (hwe y)
    refine (hc j).congr ?_
    filter_upwards [hs] with z hz
    have heq : (fun i => s i z) = w z :=
      sorted_eq hz.1 (hw z) (fun t => (hz.2 t).symm.trans (hwe z t))
    exact congrFun heq j
  · intro i j hij y
    exact hw y hij
  · apply Set.ext
    rintro ⟨y, t⟩
    exact (hwe y t).trans (exists_congr fun _ => eq_comm)

private theorem smooth_image_hausdorff_null
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] [BorelSpace Y]
    {d : ℝ} (hd : 0 ≤ d) {s : Set X} (hs : μH[d] s = 0)
    {f : X → Y} (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    μH[d] (f '' s) = 0 := by
  classical
  obtain ⟨b, hb, _, hbase⟩ := TopologicalSpace.exists_countable_basis X
  let C : Set (Set X) :=
    {U | U ∈ b ∧ μH[d] (f '' (s ∩ U)) = 0}
  have hC : C.Countable := hb.mono (fun _ h => h.1)
  letI : Countable C := hC.to_subtype
  have hz : μH[d] (⋃ U : C, f '' (s ∩ U.1)) = 0 := by
    apply measure_iUnion_null
    intro U
    exact U.2.2
  refine measure_mono_null ?_ hz
  rintro _ ⟨x, hx, rfl⟩
  have hloc : ∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := by
    first
    | exact (hf x hx).exists_lipschitzOnWith
    | obtain ⟨U, hU, K, hK⟩ := (hf x hx).exists_lipschitzOnWith
      exact ⟨K, U, hU, hK⟩
  obtain ⟨K, U, hU, hK⟩ := hloc
  obtain ⟨V, hV, hxV, hVU⟩ := hbase.mem_nhds_iff.mp hU
  have hl : LipschitzOnWith K f (s ∩ V) :=
    hK.mono (fun _ hh => hVU hh.2)
  have hnull : μH[d] (s ∩ V) = 0 :=
    measure_mono_null inter_subset_left hs
  have him : μH[d] (f '' (s ∩ V)) = 0 := by
    have hle := hl.hausdorffMeasure_image_le hd
    rw [hnull, mul_zero] at hle
    exact le_antisymm hle bot_le
  exact mem_iUnion.mpr ⟨⟨V, hV, him⟩, ⟨x, ⟨hx, hxV⟩, rfl⟩⟩

private theorem euclidean_open_hausdorff_ne_zero {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (ho : IsOpen U)
    (hne : U.Nonempty) :
    μH[(m : ℝ)] U ≠ 0 := by
  have hdim : (m : ℝ) =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) := by
    simp
  rw [hdim]
  exact (ho.measure_pos _ hne).ne'

private theorem eventually_right_ne (x a : ℝ) :
    ∀ᶠ t in 𝓝[>] x, t ≠ a := by
  by_cases h : x = a
  · subst a
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (show x < t from ht).ne'
  · have hm : ({a}ᶜ : Set ℝ) ∈ 𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds h
    have he : ∀ᶠ t in 𝓝 x, t ≠ a := hm
    exact he.filter_mono nhdsWithin_le_nhds

section Shadow

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def sheetShadow (e : X ≃L[ℝ] (F × ℝ))
    (t : ℝ) (p x : X) : F :=
  (e p).1 + ((t - (e p).2) / ((e x).2 - (e p).2)) •
    ((e x).1 - (e p).1)

private theorem sheetShadow_smooth (e : X ≃L[ℝ] (F × ℝ))
    (t : ℝ) (p x : X) (hx : (e x).2 ≠ (e p).2) :
    ContDiffAt ℝ 1 (sheetShadow e t p) x := by
  have hc : ContDiffAt ℝ 1 (fun w => e w) x :=
    e.contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ 1 (fun w => (e w).1) x := hc.fst
  have h₂ : ContDiffAt ℝ 1 (fun w => (e w).2) x := hc.snd
  have hden : ContDiffAt ℝ 1 (fun w => (e w).2 - (e p).2) x :=
    h₂.sub contDiffAt_const
  have hquot : ContDiffAt ℝ 1
      (fun w => (t - (e p).2) / ((e w).2 - (e p).2)) x :=
    contDiffAt_const.div hden (sub_ne_zero.mpr hx)
  exact contDiffAt_const.add (hquot.smul (h₁.sub contDiffAt_const))

private theorem sheetShadow_hit (e : X ≃L[ℝ] (F × ℝ))
    {t : ℝ} {p : X} (ht : t ≠ (e p).2) (u : F)
    {a b : ℝ} (hb : 0 < b) (hab : a + b = 1) :
    (e (a • p + b • e.symm (u, t))).2 ≠ (e p).2 ∧
      sheetShadow e t p (a • p + b • e.symm (u, t)) = u := by
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  have he : e (a • p + b • e.symm (u, t)) =
      a • e p + b • (u, t) := by
    rw [map_add, map_smul, map_smul, e.apply_symm_apply]
  have h₂ : (e (a • p + b • e.symm (u, t))).2 - (e p).2 =
      b * (t - (e p).2) := by
    rw [he]
    change a * (e p).2 + b * t - (e p).2 = b * (t - (e p).2)
    rw [ha, sub_mul, one_mul, mul_sub]
    abel
  have h₁ : (e (a • p + b • e.symm (u, t))).1 - (e p).1 =
      b • (u - (e p).1) := by
    rw [he]
    change a • (e p).1 + b • u - (e p).1 = b • (u - (e p).1)
    rw [ha, sub_smul, one_smul, smul_sub]
    abel
  have hn : b * (t - (e p).2) ≠ 0 :=
    mul_ne_zero hb.ne' (sub_ne_zero.mpr ht)
  have hr : (t - (e p).2) / (b * (t - (e p).2)) * b = 1 := by
    rw [div_mul_eq_mul_div, mul_comm (t - (e p).2) b, div_self hn]
  constructor
  · apply sub_ne_zero.mp
    rw [h₂]
    exact hn
  · unfold sheetShadow
    rw [h₂, h₁, smul_smul, hr, one_smul]
    abel

end Shadow

private theorem shadow_image_null {n m : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ))
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : μH[(m : ℝ)] G = 0) (t : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    μH[(m : ℝ)] (sheetShadow e t p ''
      (G ∩ {x | (e x).2 ≠ (e p).2})) = 0 := by
  apply smooth_image_hausdorff_null (Nat.cast_nonneg m)
    (measure_mono_null inter_subset_left hG)
  intro x hx
  exact sheetShadow_smooth e t p x hx.2

private theorem exists_avoiding_vertex {n m : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ))
    {P G : Set (EuclideanSpace ℝ (Fin n))}
    (hint : (interior P).Nonempty) (hG : μH[(m : ℝ)] G = 0)
    (p q : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ P,
      (∀ a b : ℝ, 0 < b → a + b = 1 → a • p + b • z ∉ G) ∧
      (∀ a b : ℝ, 0 < b → a + b = 1 → a • q + b • z ∉ G) := by
  classical
  obtain ⟨x, hx⟩ := hint
  have hc : Continuous (fun t : ℝ => e.symm ((e x).1, t)) :=
    e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hmem : e.symm ((e x).1, (e x).2) ∈ interior P := by
    simpa only [Prod.mk.eta, e.symm_apply_apply] using hx
  have hnear : ∀ᶠ t in 𝓝 (e x).2, e.symm ((e x).1, t) ∈ interior P :=
    hc.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hmem)
  have hright : ∀ᶠ t in 𝓝[>] (e x).2,
      e.symm ((e x).1, t) ∈ interior P :=
    hnear.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htp, htq⟩ :=
    (hright.and ((eventually_right_ne (e x).2 (e p).2).and
      (eventually_right_ne (e x).2 (e q).2))).exists
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    {u | e.symm (u, t) ∈ interior P}
  have huopen : IsOpen U :=
    isOpen_interior.preimage
      (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hune : U.Nonempty := ⟨(e x).1, ht⟩
  let S := fun r : EuclideanSpace ℝ (Fin n) =>
    sheetShadow e t r '' (G ∩ {w | (e w).2 ≠ (e r).2})
  have hS : ∀ r, μH[(m : ℝ)] (S r) = 0 :=
    fun r => shadow_image_null e hG t r
  have hnot : ¬ U ⊆ S p ∪ S q := by
    intro hsub
    exact euclidean_open_hausdorff_ne_zero huopen hune
      (measure_mono_null hsub (measure_union_null (hS p) (hS q)))
  obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp hnot
  have hgood : ∀ r : EuclideanSpace ℝ (Fin n),
      t ≠ (e r).2 → u ∉ S r →
      ∀ a b : ℝ, 0 < b → a + b = 1 →
        a • r + b • e.symm (u, t) ∉ G := by
    intro r hr hur a b hb hab hw
    obtain ⟨hw₁, hw₂⟩ := sheetShadow_hit e hr u hb hab
    exact hur ⟨_, ⟨hw, hw₁⟩, hw₂⟩
  refine ⟨e.symm (u, t), interior_subset hu, ?_, ?_⟩
  · exact hgood p htp (fun h => hu' (Or.inl h))
  · exact hgood q htq (fun h => hu' (Or.inr h))

private theorem avoiding_segment_joined {n : ℕ}
    {P G : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex ℝ P) {p z : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ P \ G) (hz : z ∈ P)
    (hgood : ∀ a b : ℝ, 0 < b → a + b = 1 → a • p + b • z ∉ G) :
    JoinedIn (P \ G) p z := by
  have hseg : segment ℝ p z ⊆ P \ G := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hP hp.1 hz ha hb hab, ?_⟩
    rcases eq_or_lt_of_le hb with h | h
    · have hb0 : b = 0 := h.symm
      subst b
      have ha1 : a = 1 := by simpa using hab
      simpa [ha1] using hp.2
    · exact hgood a b h hab
  have hpath : IsPathConnected (segment ℝ p z) :=
    (convex_segment p z).isPathConnected ⟨p, left_mem_segment ℝ p z⟩
  exact (hpath.joinedIn p (left_mem_segment ℝ p z)
    z (right_mem_segment ℝ p z)).mono hseg

/-- **The base stays connected.**  In dimension `n ≥ 2` a convex set with interior points stays path connected if
a set of `(n - 1)`-dimensional measure zero is removed. -/
theorem isPathConnected_diff_of_null {n : ℕ} (hn : 2 ≤ n) {P G : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex ℝ P) (hint : (interior P).Nonempty) (hG : μH[(n : ℝ) - 1] G = 0) :
    IsPathConnected (P \ G) := by
  classical
  have hd : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [hd] at hG
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := by
    simp [Module.finrank_prod] <;> omega
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := by
    first
    | exact (LinearEquiv.ofFinrankEq _ _ hdim).toContinuousLinearEquiv
    | exact (LinearEquiv.ofFinrankEq ℝ _ _ hdim).toContinuousLinearEquiv
  obtain ⟨p, hp, hgood, _⟩ := exists_avoiding_vertex e hint hG 0 0
  have hp' : p ∈ P \ G := by
    refine ⟨hp, ?_⟩
    simpa using hgood 0 1 zero_lt_one (zero_add 1)
  refine ⟨p, hp', ?_⟩
  intro q hq
  obtain ⟨z, hz, hpz, hqz⟩ := exists_avoiding_vertex e hint hG p q
  exact (avoiding_segment_joined hP hp' hz hpz).trans
    (avoiding_segment_joined hP hq hz hqz).symm

end FreeBoundaryYau
