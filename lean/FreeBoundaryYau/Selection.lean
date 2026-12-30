-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The greedy choice of disjoint sets on the cubical grid

The combinatorial step in the proof of Lemma 4.3 (almost-minimizing slices).
-/

@[expose] public section

namespace FreeBoundaryYau

private theorem remaining_card {P V : Type*} [MetricSpace P] [DecidableEq V]
    {S : Finset V} {v : V} (hv : v ∈ S)
    (r : V → Prop) [DecidablePred r]
    (F F' : Finset (Set P)) {A : Set P}
    (hmem : ∀ B, B ∈ F' ↔ B ∈ F ∧ (r v → Disjoint B A))
    (hA : Bornology.IsBounded A) (hspread : IsSpread F)
    (hmin : ∀ B ∈ F, Metric.diam A ≤ Metric.diam B)
    (hcard : (S.filter r).card < F.card) :
    ((S.erase v).filter r).card < F'.card := by
  classical
  have hinc : (S.erase v).filter r ⊆ S.filter r := by
    intro w hw
    obtain ⟨hw', hr⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hw').2, hr⟩
  by_cases hex : ∃ B ∈ F, r v ∧ ¬ Disjoint B A
  · obtain ⟨B, hB, hrv, hBA⟩ := hex
    have hdeg : ((S.erase v).filter r).card < (S.filter r).card := by
      apply Finset.card_lt_card
      refine ⟨hinc, ?_⟩
      intro hin
      have hv' : v ∈ (S.erase v).filter r :=
        hin (Finset.mem_filter.mpr ⟨hv, hrv⟩)
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hv').1).1 rfl
    have hsub : F.erase B ⊆ F' := by
      intro C hC'
      obtain ⟨hCB, hC⟩ := Finset.mem_erase.mp hC'
      refine (hmem C).mpr ⟨hC, fun _ => ?_⟩
      apply Set.disjoint_left.mpr
      intro y hyC hyA
      apply hBA
      apply Set.disjoint_left.mpr
      intro x hxB hxA
      have hle : dist y x ≤ min (Metric.diam C) (Metric.diam B) :=
        (Metric.dist_le_diam_of_mem hA hyA hxA).trans
          (le_min (hmin C hC) (hmin B hB))
      exact (not_lt_of_ge hle) (hspread C hC B hB hCB y hyC x hxB)
    have hsize := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hB] at hsize
    omega
  · have hsub : F ⊆ F' := by
      intro B hB
      refine (hmem B).mpr ⟨hB, fun hrv => ?_⟩
      by_contra hBA
      exact hex ⟨B, hB, hrv, hBA⟩
    exact lt_of_le_of_lt (Finset.card_le_card hinc)
      (lt_of_lt_of_le hcard (Finset.card_le_card hsub))

private theorem selection_on_finset {P V : Type*} [MetricSpace P] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ v w, R v w → R w v) (hirr : ∀ v, ¬ R v v)
    (S : Finset V) (F : V → Finset (Set P))
    (hbd : ∀ v ∈ S, ∀ U ∈ F v, Bornology.IsBounded U)
    (hspread : ∀ v ∈ S, IsSpread (F v))
    (hcard : ∀ v ∈ S, (S.filter (R v)).card < (F v).card) :
    ∃ U : V → Set P, (∀ v ∈ S, U v ∈ F v) ∧
      ∀ v ∈ S, ∀ w ∈ S, R v w → Disjoint (U v) (U w) := by
  classical
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      exact ⟨fun _ => ∅, by simp, by simp⟩
    have hne : (S.biUnion F).Nonempty := by
      obtain ⟨w, hw⟩ := hS
      have hp : 0 < (F w).card :=
        lt_of_le_of_lt (Nat.zero_le _) (hcard w hw)
      obtain ⟨B, hB⟩ := Finset.card_pos.mp hp
      exact ⟨B, Finset.mem_biUnion.mpr ⟨w, hw, hB⟩⟩
    obtain ⟨A, hA, hmin⟩ :=
      (S.biUnion F).exists_min_image (fun B => Metric.diam B) hne
    obtain ⟨v, hv, hAv⟩ := Finset.mem_biUnion.mp hA
    let F' : V → Finset (Set P) :=
      fun w => (F w).filter (fun B => R w v → Disjoint B A)
    have hmem (w : V) (B : Set P) :
        B ∈ F' w ↔ B ∈ F w ∧ (R w v → Disjoint B A) := by
      exact Finset.mem_filter
    have hbd' : ∀ w ∈ S.erase v, ∀ B ∈ F' w, Bornology.IsBounded B := by
      intro w hw B hB
      exact hbd w (Finset.mem_erase.mp hw).2 B ((hmem w B).mp hB).1
    have hspread' : ∀ w ∈ S.erase v, IsSpread (F' w) := by
      intro w hw B hB C hC
      exact hspread w (Finset.mem_erase.mp hw).2
        B ((hmem w B).mp hB).1 C ((hmem w C).mp hC).1
    have hcard' : ∀ w ∈ S.erase v,
        ((S.erase v).filter (R w)).card < (F' w).card := by
      intro w hw
      have hwS := (Finset.mem_erase.mp hw).2
      refine remaining_card hv (R w) (F w) (F' w) (hmem w)
        (hbd v hv A hAv) (hspread w hwS) ?_ (hcard w hwS)
      intro B hB
      exact hmin B (Finset.mem_biUnion.mpr ⟨w, hwS, hB⟩)
    have hlt : S.erase v ⊂ S := by
      refine ⟨fun w hw => (Finset.mem_erase.mp hw).2, ?_⟩
      intro hin
      exact (Finset.mem_erase.mp (hin hv)).1 rfl
    obtain ⟨U, hU, hdis⟩ := ih (S.erase v) hlt F' hbd' hspread' hcard'
    have hrest : ∀ w ∈ S, w ≠ v →
        U w ∈ F w ∧ (R w v → Disjoint (U w) A) := by
      intro w hw hwv
      exact (hmem w (U w)).mp (hU w (Finset.mem_erase.mpr ⟨hwv, hw⟩))
    refine ⟨fun w => if w = v then A else U w, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst w
        simpa using hAv
      · simpa only [if_neg hwv] using (hrest w hw hwv).1
    · intro w hw z hz hwz
      by_cases hwv : w = v
      · subst w
        have hzv : z ≠ v := by
          intro he
          subst z
          exact hirr v hwz
        simpa [hzv] using ((hrest z hz hzv).2 (hsymm v z hwz)).symm
      · by_cases hzv : z = v
        · subst z
          simpa [hwv] using (hrest w hw hwv).2 hwz
        · simpa only [if_neg hwv, if_neg hzv] using
            hdis w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
              z (Finset.mem_erase.mpr ⟨hzv, hz⟩) hwz

/-- If every vertex of a finite graph carries a spread family with more sets than the vertex has
neighbors, then one can choose a set at every vertex such that neighbors have disjoint sets. -/
theorem exists_disjoint_selection {P V : Type*} [MetricSpace P] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : V → Finset (Set P))
    (hbd : ∀ v, ∀ U ∈ F v, Bornology.IsBounded U) (hspread : ∀ v, IsSpread (F v))
    (hcard : ∀ v, G.degree v < (F v).card) :
    ∃ U : V → Set P, (∀ v, U v ∈ F v) ∧ ∀ v w, G.Adj v w → Disjoint (U v) (U w) := by
  have hc : ∀ v ∈ (Finset.univ : Finset V),
      (Finset.univ.filter (G.Adj v)).card < (F v).card := by
    intro v _
    have hsub : Finset.univ.filter (G.Adj v) ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hw).2
    have hle : (Finset.univ.filter (G.Adj v)).card ≤ G.degree v := by
      simpa using Finset.card_le_card hsub
    exact lt_of_le_of_lt hle (hcard v)
  obtain ⟨U, hU, hdis⟩ :=
    selection_on_finset G.Adj (fun _ _ h => h.symm) (fun _ h => h.ne rfl)
      Finset.univ F (fun v _ => hbd v) (fun v _ => hspread v) hc
  exact ⟨U, fun v => hU v (Finset.mem_univ v),
    fun v w => hdis v (Finset.mem_univ v) w (Finset.mem_univ w)⟩

private theorem grid_box_card {m : ℕ} (v : Fin m → ℤ)
    (T : Finset (Fin m → ℤ))
    (h : ∀ w ∈ T, ∀ i, |v i - w i| ≤ 2) :
    T.card ≤ 5 ^ m := by
  classical
  let f : ↥T → Fin m → Fin 5 := fun w i =>
    ⟨(w.val i - v i + 2).toNat, by
      have hb := abs_le.mp (h w.val w.property i)
      omega⟩
  have hf : Function.Injective f := by
    intro w z he
    apply Subtype.ext
    funext i
    have hw := abs_le.mp (h w.val w.property i)
    have hz := abs_le.mp (h z.val z.property i)
    have he' : (w.val i - v i + 2).toNat = (z.val i - v i + 2).toNat :=
      congrArg (fun k : Fin 5 => k.val) (congrFun he i)
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

/-- The choice on a finite set of vertices of the cubical grid of dimension `m`, with at least `5 ^ m`
bounded sets at every vertex.  If the family at every vertex is spread (`IsSpread`), then one can choose one
set at each vertex such that vertices at distance at most two get disjoint sets. -/
theorem exists_disjoint_selection_grid {P : Type*} [MetricSpace P] {m : ℕ}
    (V : Finset (Fin m → ℤ)) (F : (Fin m → ℤ) → Finset (Set P))
    (hbd : ∀ v ∈ V, ∀ U ∈ F v, Bornology.IsBounded U) (hspread : ∀ v ∈ V, IsSpread (F v))
    (hcard : ∀ v ∈ V, 5 ^ m ≤ (F v).card) :
    ∃ U : (Fin m → ℤ) → Set P, (∀ v ∈ V, U v ∈ F v) ∧
      ∀ v ∈ V, ∀ w ∈ V, v ≠ w → (∀ i, |v i - w i| ≤ 2) → Disjoint (U v) (U w) := by
  classical
  let R : (Fin m → ℤ) → (Fin m → ℤ) → Prop :=
    fun v w => v ≠ w ∧ ∀ i, |v i - w i| ≤ 2
  have hsymm : ∀ v w, R v w → R w v := by
    intro v w h
    refine ⟨Ne.symm h.1, fun i => ?_⟩
    rw [abs_sub_comm]
    exact h.2 i
  have hirr : ∀ v, ¬ R v v := fun _ h => h.1 rfl
  have hc : ∀ v ∈ V, (V.filter (R v)).card < (F v).card := by
    intro v hv
    have hv' : v ∉ V.filter (R v) := by
      intro h
      exact hirr v (Finset.mem_filter.mp h).2
    have hle : (insert v (V.filter (R v))).card ≤ 5 ^ m := by
      apply grid_box_card v
      intro w hw
      rcases Finset.mem_insert.mp hw with he | hw'
      · subst w
        intro i
        simp
      · exact (Finset.mem_filter.mp hw').2.2
    have hbound : (V.filter (R v)).card + 1 ≤ 5 ^ m := by
      simpa [hv'] using hle
    exact lt_of_lt_of_le (Nat.lt_of_succ_le hbound) (hcard v hv)
  obtain ⟨U, hU, hdis⟩ :=
    selection_on_finset R hsymm hirr V F hbd hspread hc
  exact ⟨U, hU, fun v hv w hw hne hclose => hdis v hv w hw ⟨hne, hclose⟩⟩

end FreeBoundaryYau
