-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Tactic.Group

/-!
# Crossing parity

A closed set `T` that is locally a two-sided hypersurface divides a simply connected space into two sides: there
is a function with values `1` and `-1`, constant near each point outside `T`, that changes its sign across `T`.
This is the crossing parity of Section 2.  The proof is the one of the double cover: the local side functions
define a covering map with two sheets, and it has a section.  It is enough that a dense simply connected part
of the space is connected in small neighborhoods of all points.
-/

@[expose] public section

open Set Filter Topology Bundle

noncomputable section

namespace FreeBoundaryYau

section Parity

variable {Y : Type*} [TopologicalSpace Y]

/-- **Local signs that agree up to a sign come from a global sign.**  The transition functions define a covering
map with two sheets over `Y`.  It has a section over the simply connected space `A`, and the section extends. -/
theorem exists_global_sign {T : Set Y} (hT : Dense Tᶜ) {V : Y → Set Y} (hV : ∀ i, IsOpen (V i))
    (hVm : ∀ i, i ∈ V i) {sgn : Y → Y → ℤˣ}
    (compat : ∀ i j z, z ∈ V i ∧ z ∈ V j → ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ T → sgn j w = ε * sgn i w)
    {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (φ : C(A, Y))
    (hφ : ∀ y, ∀ N ∈ 𝓝 y, ∃ B ∈ 𝓝 y, B ⊆ N ∧ (φ ⁻¹' B).Nonempty ∧ IsPreconnected (φ ⁻¹' B)) :
    ∃ s : Y → ℤˣ, ∀ i, ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 i, w ∉ T → s w = ε * sgn i w := by
  classical
  have uniq : ∀ {z : Y} {a b : Y → ℤˣ} {ε ε' : ℤˣ}, (∀ᶠ w in 𝓝 z, w ∉ T → a w = ε * b w) →
      (∀ᶠ w in 𝓝 z, w ∉ T → a w = ε' * b w) → ε = ε' := by
    intro z a b ε ε' h1 h2
    obtain ⟨w, hw, h3⟩ := ((mem_closure_iff_frequently.1 (hT z)).and_eventually (h1.and h2)).exists
    exact mul_right_cancel ((h3.1 hw).symm.trans (h3.2 hw))
  let c : Y → Y → Y → ℤˣ := fun i j z => if h : z ∈ V i ∧ z ∈ V j then (compat i j z h).choose else 1
  have hc : ∀ i j z, z ∈ V i ∧ z ∈ V j → ∀ᶠ w in 𝓝 z, w ∉ T → sgn j w = c i j z * sgn i w := by
    intro i j z h
    have h1 := (compat i j z h).choose_spec
    simp only [c, dif_pos h]
    exact h1
  have hcl : ∀ i j z, z ∈ V i ∧ z ∈ V j → ∀ᶠ w in 𝓝 z, c i j w = c i j z := by
    intro i j z h
    filter_upwards [(hc i j z h).eventually_nhds, (hV i).mem_nhds h.1, (hV j).mem_nhds h.2] with w h1 h2 h3
    exact uniq (hc i j w ⟨h2, h3⟩) h1
  let Z : FiberBundleCore Y Y ℤˣ :=
    { baseSet := V
      isOpen_baseSet := hV
      indexAt := id
      mem_baseSet_at := hVm
      coordChange := fun i j z v => c i j z * v
      coordChange_self := fun i z hz v => by
        have h1 : c i i z = 1 := uniq (a := sgn i) (b := sgn i) (hc i i z ⟨hz, hz⟩)
          (Eventually.of_forall fun w _ => (one_mul _).symm)
        rw [h1, one_mul]
      continuousOn_coordChange := fun i j => by
        rintro ⟨z, v⟩ ⟨hz, -⟩
        have h1 : ContinuousAt (fun p : Y × ℤˣ => c i j z * p.2) (z, v) :=
          (continuous_const.mul continuous_snd).continuousAt
        refine (h1.congr ?_).continuousWithinAt
        filter_upwards [(continuous_fst.tendsto (z, v)).eventually (hcl i j z hz)] with p hp
        rw [hp]
      coordChange_comp := fun i j k z hz v => by
        have h1 : c j k z * c i j z = c i k z := by
          refine uniq (a := sgn k) (b := sgn i) ?_ (hc i k z ⟨hz.1.1, hz.2⟩)
          filter_upwards [hc i j z hz.1, hc j k z ⟨hz.1.2, hz.2⟩] with w h1 h2 hw
          rw [h2 hw, h1 hw, mul_assoc]
        rw [← mul_assoc, h1] }
  have cov : IsCoveringMap (π ℤˣ Z.Fiber) := FiberBundle.isCoveringMap
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts φ a₀ (⟨φ a₀, (1 : ℤˣ)⟩ : Z.TotalSpace) rfl
  have hFp : ∀ a, (F a).proj = φ a := fun a => congrFun hF a
  let g : Y → A → ℤˣ := fun i a => (Z.localTriv i (F a)).2
  have hgc : ∀ i, ContinuousOn (g i) (φ ⁻¹' V i) := by
    intro i a ha
    have h1 : F a ∈ (Z.localTriv i).source := by
      rw [Z.mem_localTriv_source, ← Z.baseSet_at]
      change (F a).proj ∈ V i
      rw [hFp]; exact ha
    have h2 : ContinuousAt (Z.localTriv i) (F a) :=
      (Z.localTriv i).toOpenPartialHomeomorph.continuousAt h1
    exact (continuous_snd.continuousAt.comp (h2.comp F.continuous.continuousAt)).continuousWithinAt
  let sn : A → ℤˣ := fun a => (F a).snd
  have hgv : ∀ i a, g i a = c (φ a) i (φ a) * sn a := by
    intro i a
    have h1 : g i a = c (F a).proj i (F a).proj * sn a := by
      simp only [g]
      rw [Z.localTriv_apply]
      rfl
    rw [h1, hFp]
  have hgch : ∀ i j a, φ a ∈ V i → φ a ∈ V j → g j a = c i j (φ a) * g i a := by
    intro i j a hi hj
    have h1 := Z.coordChange_comp (φ a) i j (φ a) ⟨⟨hVm _, hi⟩, hj⟩ (sn a)
    rw [hgv, hgv]
    exact h1.symm
  choose! B hB hBV hBn hBc using fun y => hφ y (V y) ((hV y).mem_nhds (hVm y))
  choose a ha using hBn
  have hconst : ∀ y, ∀ b ∈ φ ⁻¹' B y, g y b = g y (a y) := fun y b hb =>
    (hBc y).constant ((hgc y).mono (preimage_mono (hBV y))) hb (ha y)
  refine ⟨fun w => g w (a w) * sgn w w, fun i => ⟨g i (a i), ?_⟩⟩
  filter_upwards [eventually_mem_nhds_iff.2 (hB i)] with w hw hwT
  have hwi : w ∈ V i := hBV i (mem_of_mem_nhds hw)
  obtain ⟨D, -, hDN, ⟨b, hb⟩, -⟩ := hφ w _ (inter_mem (inter_mem hw (hB w)) (hcl i w w ⟨hwi, hVm w⟩))
  have h1 : g w (a w) = c i w w * g i (a i) := by
    rw [← hconst w b (hDN hb).1.2, ← hconst i b (hDN hb).1.1,
      hgch i w b (hBV i (hDN hb).1.1) (hBV w (hDN hb).1.2)]
    congr 1
    exact (hDN hb).2
  have h2 : sgn w w = c i w w * sgn i w := (hc i w w ⟨hwi, hVm w⟩).self_of_nhds hwT
  rw [h1, h2]
  calc c i w w * g i (a i) * (c i w w * sgn i w) = (c i w w * c i w w) * (g i (a i) * sgn i w) := by
        rw [mul_mul_mul_comm]
    _ = g i (a i) * sgn i w := by rw [Int.units_mul_self, one_mul]

/-- The open set `Q` is divided by `T` into the open sets `P` and `R`, and each point of `T` in `Q` lies in the closure of
both. -/
structure IsBox (T Q P R : Set Y) : Prop where
  isOpen : IsOpen Q
  isOpen_left : IsOpen P
  isOpen_right : IsOpen R
  disjoint : Disjoint P R
  union : P ∪ R = Q \ T
  mem_left : ∀ z ∈ Q ∩ T, z ∈ closure P
  mem_right : ∀ z ∈ Q ∩ T, z ∈ closure R

open scoped Classical in
/-- The sign that is `1` on `P` and `-1` elsewhere. -/
def boxSign (P : Set Y) (w : Y) : ℤˣ := if w ∈ P then 1 else -1

/-- Two ways to divide a neighborhood of a point of `T` agree up to a sign. -/
theorem IsBox.boxSign_eq {T Q P R Q' P' R' : Set Y} (h : IsBox T Q P R) (h' : IsBox T Q' P' R')
    (hP' : IsPreconnected P') (hR' : IsPreconnected R') (hQ : Q' ⊆ Q) {z : Y} (hz : z ∈ Q' ∩ T) :
    ∃ ε : ℤˣ, ∀ w ∈ Q', w ∉ T → boxSign P w = ε * boxSign P' w := by
  have hsub : ∀ w ∈ P' ∪ R', w ∈ P ∪ R := fun w hw => by
    rw [h'.union] at hw
    rw [h.union]
    exact ⟨hQ hw.1, hw.2⟩
  have h1 := hP'.subset_or_subset h.isOpen_left h.isOpen_right h.disjoint
    (fun w hw => hsub w (Or.inl hw))
  have h2 := hR'.subset_or_subset h.isOpen_left h.isOpen_right h.disjoint
    (fun w hw => hsub w (Or.inr hw))
  have hmem : ∀ w ∈ Q', w ∉ T → w ∈ P' ∨ w ∈ R' := fun w hw hwT => by
    have h3 : w ∈ P' ∪ R' := by rw [h'.union]; exact ⟨hw, hwT⟩
    exact h3
  -- not both on the same side
  have hnot : ∀ D : Set Y, IsOpen D → D ⊆ Q \ T → z ∈ closure D → ∃ w ∈ D, w ∈ P' ∨ w ∈ R' := by
    intro D _ hDT hzD
    obtain ⟨w, hwQ, hwD⟩ := mem_closure_iff.1 hzD Q' h'.isOpen hz.1
    exact ⟨w, hwD, hmem w hwQ (hDT hwD).2⟩
  have hzQ : z ∈ Q ∩ T := ⟨hQ hz.1, hz.2⟩
  obtain ⟨p, hpP, hp⟩ := hnot P h.isOpen_left (h.union ▸ subset_union_left) (h.mem_left z hzQ)
  obtain ⟨r, hrR, hr⟩ := hnot R h.isOpen_right (h.union ▸ subset_union_right) (h.mem_right z hzQ)
  have hPR : ∀ w ∈ P, w ∉ R := fun w h3 h4 => disjoint_left.1 h.disjoint h3 h4
  have hPR' : ∀ w ∈ P', w ∉ R' := fun w h3 h4 => disjoint_left.1 h'.disjoint h3 h4
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd hrR (hPR r (hr.elim (fun h => h1 h) fun h => h2 h))
  · refine ⟨1, fun w hw hwT => ?_⟩
    rcases hmem w hw hwT with h3 | h3
    · simp [boxSign, h1 h3, h3]
    · have h4 : w ∉ P := fun h5 => hPR w h5 (h2 h3)
      have h5 : w ∉ P' := fun h6 => hPR' w h6 h3
      simp [boxSign, h4, h5]
  · refine ⟨-1, fun w hw hwT => ?_⟩
    rcases hmem w hw hwT with h3 | h3
    · have h4 : w ∉ P := fun h5 => hPR w h5 (h1 h3)
      simp [boxSign, h4, h3]
    · have h5 : w ∉ P' := fun h6 => hPR' w h6 h3
      simp [boxSign, h2 h3, h5]
  · exact absurd (hp.elim (fun h => h1 h) fun h => h2 h) (hPR p hpP)

theorem IsBox.eventually_boxSign {T Q P R : Set Y} (h : IsBox T Q P R) {z : Y} (hz : z ∈ Q) (hzT : z ∉ T) :
    ∀ᶠ w in 𝓝 z, boxSign P w = boxSign P z := by
  have h1 : z ∈ P ∪ R := by rw [h.union]; exact ⟨hz, hzT⟩
  rcases h1 with h1 | h1
  · filter_upwards [h.isOpen_left.mem_nhds h1] with w hw
    simp [boxSign, h1, hw]
  · filter_upwards [h.isOpen_right.mem_nhds h1] with w hw
    have h2 : w ∉ P := fun h3 => disjoint_left.1 h.disjoint h3 hw
    have h3 : z ∉ P := fun h3 => disjoint_left.1 h.disjoint h3 h1
    simp [boxSign, h2, h3]

/-- **The crossing parity.**  Let the closed set `T` divide small connected neighborhoods of each of its points into two
connected sides, and let the simply connected space `A` be mapped to `Y` so that small neighborhoods have nonempty
connected preimages.  Then a sign on `Y` is constant near every point outside `T` and changes across `T`. -/
theorem exists_parity {T : Set Y} (hTc : IsClosed T)
    (hbox : ∀ z ∈ T, ∀ N ∈ 𝓝 z, ∃ Q P R, IsBox T Q P R ∧ IsPreconnected P ∧ IsPreconnected R ∧ z ∈ Q ∧ Q ⊆ N)
    {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (φ : C(A, Y))
    (hφ : ∀ y, ∀ N ∈ 𝓝 y, ∃ B ∈ 𝓝 y, B ⊆ N ∧ (φ ⁻¹' B).Nonempty ∧ IsPreconnected (φ ⁻¹' B)) :
    ∃ s : Y → ℤˣ, (∀ z ∉ T, ∀ᶠ w in 𝓝 z, s w = s z) ∧
      ∀ z ∈ T, ∀ Q P R, IsBox T Q P R → z ∈ Q → ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ T → s w = ε * boxSign P w := by
  classical
  choose! Q P R hb hPc hRc hzQ _ using fun z (hz : z ∈ T) => hbox z hz univ univ_mem
  have hT : Dense Tᶜ := by
    intro z
    by_cases hz : z ∈ T
    · refine closure_mono ?_ ((hb z hz).mem_left z ⟨hzQ z hz, hz⟩)
      intro w hw
      have h1 : w ∈ P z ∪ R z := Or.inl hw
      rw [(hb z hz).union] at h1
      exact h1.2
    · exact subset_closure hz
  let V : Y → Set Y := fun i => if i ∈ T then Q i else Tᶜ
  let sgn : Y → Y → ℤˣ := fun i w => if i ∈ T then boxSign (P i) w else 1
  have hVT : ∀ i ∈ T, V i = Q i := fun i hi => if_pos hi
  have hVT' : ∀ i ∉ T, V i = Tᶜ := fun i hi => if_neg hi
  have hsT : ∀ i ∈ T, sgn i = boxSign (P i) := fun i hi => funext fun w => if_pos hi
  have hsT' : ∀ i ∉ T, sgn i = fun _ => 1 := fun i hi => funext fun w => if_neg hi
  -- every box agrees with every other one near a point of `T`, up to a sign
  have key : ∀ z ∈ T, ∀ Q₁ P₁ R₁ Q₂ P₂ R₂, IsBox T Q₁ P₁ R₁ → IsBox T Q₂ P₂ R₂ → z ∈ Q₁ → z ∈ Q₂ →
      ∃ ε : ℤˣ, ∀ᶠ w in 𝓝 z, w ∉ T → boxSign P₂ w = ε * boxSign P₁ w := by
    intro z hz Q₁ P₁ R₁ Q₂ P₂ R₂ h1 h2 hz1 hz2
    obtain ⟨Q', P', R', h', hP', hR', hzQ', hQ'⟩ :=
      hbox z hz (Q₁ ∩ Q₂) (inter_mem (h1.isOpen.mem_nhds hz1) (h2.isOpen.mem_nhds hz2))
    obtain ⟨ε₁, hε₁⟩ := h1.boxSign_eq h' hP' hR' (hQ'.trans inter_subset_left) ⟨hzQ', hz⟩
    obtain ⟨ε₂, hε₂⟩ := h2.boxSign_eq h' hP' hR' (hQ'.trans inter_subset_right) ⟨hzQ', hz⟩
    refine ⟨ε₂ * ε₁, ?_⟩
    filter_upwards [h'.isOpen.mem_nhds hzQ'] with w hw hwT
    rw [hε₁ w hw hwT, hε₂ w hw hwT, mul_assoc, ← mul_assoc ε₁, Int.units_mul_self, one_mul]
  have hloc : ∀ i z, z ∈ V i → z ∉ T → ∀ᶠ w in 𝓝 z, sgn i w = sgn i z := by
    intro i z hz hzT
    by_cases hi : i ∈ T
    · rw [hVT i hi] at hz
      rw [hsT i hi]
      exact (hb i hi).eventually_boxSign hz hzT
    · rw [hsT' i hi]
      exact Eventually.of_forall fun _ => rfl
  obtain ⟨s, hs⟩ := exists_global_sign (V := V) (sgn := sgn) hT
    (fun i => by
      by_cases hi : i ∈ T
      · rw [hVT i hi]; exact (hb i hi).isOpen
      · rw [hVT' i hi]; exact hTc.isOpen_compl)
    (fun i => by
      by_cases hi : i ∈ T
      · rw [hVT i hi]; exact hzQ i hi
      · rw [hVT' i hi]; exact hi)
    (fun i j z hz => by
      by_cases hzT : z ∈ T
      · have hi : i ∈ T := by
          by_contra hi
          have h1 := hz.1
          rw [hVT' i hi] at h1
          exact h1 hzT
        have hj : j ∈ T := by
          by_contra hj
          have h1 := hz.2
          rw [hVT' j hj] at h1
          exact h1 hzT
        rw [hsT i hi, hsT j hj]
        have h1 := hz.1
        have h2 := hz.2
        rw [hVT i hi] at h1
        rw [hVT j hj] at h2
        exact key z hzT _ _ _ _ _ _ (hb i hi) (hb j hj) h1 h2
      · refine ⟨sgn j z * sgn i z, ?_⟩
        filter_upwards [hloc i z hz.1 hzT, hloc j z hz.2 hzT] with w h1 h2 _
        rw [h1, h2, mul_assoc, Int.units_mul_self, mul_one])
    φ hφ
  refine ⟨s, fun z hz => ?_, fun z hz Q₁ P₁ R₁ h₁ hz₁ => ?_⟩
  · obtain ⟨ε, hε⟩ := hs z
    rw [hsT' z hz] at hε
    filter_upwards [hε, hTc.isOpen_compl.mem_nhds hz] with w h1 h2
    rw [h1 h2, hε.self_of_nhds hz]
  · obtain ⟨ε, hε⟩ := hs z
    rw [hsT z hz] at hε
    obtain ⟨ε', hε'⟩ := key z hz _ _ _ _ _ _ h₁ (hb z hz) hz₁ (hzQ z hz)
    refine ⟨ε * ε', ?_⟩
    filter_upwards [hε, hε'] with w h1 h2 hw
    rw [h1 hw, h2 hw, mul_assoc]

end Parity

end FreeBoundaryYau
