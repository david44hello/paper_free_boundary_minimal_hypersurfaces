-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Exclusion of the uncut case

Two steps in the proof of Proposition 2.9: small disjoint neighborhoods of a compact totally
disconnected set of cycles, and the count of the possible values of the widths.
-/

@[expose] public section

open Set Metric Filter Topology

namespace FreeBoundaryYau

private theorem eventually_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a :=
  mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)

private theorem exists_small_partition {X : Type*} [MetricSpace X] {T : Set X}
    (hT : IsCompact T) (hT' : IsTotallyDisconnected T) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (C : Fin m → Set X),
      (∀ i, IsCompact (C i) ∧ (C i).Nonempty ∧ diam (C i) ≤ 2 * r) ∧
      T = ⋃ i, C i ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) := by
  classical
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  letI : TotallyDisconnectedSpace T := by
    constructor
    intro s _ hs
    have h : (Subtype.val '' s : Set X).Subsingleton := by
      apply hT'
      · rintro _ ⟨y, _, rfl⟩
        exact y.property
      · exact hs.image Subtype.val continuous_subtype_val.continuousOn
    intro x hx y hy
    exact Subtype.ext (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  have hneigh (x : T) :
      ∃ V : Set T, IsClopen V ∧ x ∈ V ∧ V ⊆ ball x r := by
    have ho : IsOpen (ball x r) := isOpen_ball
    have hx : x ∈ ball x r := mem_ball_self hr
    first
    | obtain ⟨V, hV⟩ := compact_exists_isClopen_in_isOpen ho hx
      exact ⟨V, by tauto⟩
    | obtain ⟨V, hV⟩ := compact_exists_isClopen_in_isOpen hx ho
      exact ⟨V, by tauto⟩
    | obtain ⟨V, hV⟩ := compact_exists_isClopen_in_isOpen x (ball x r) ho hx
      exact ⟨V, by tauto⟩
    | obtain ⟨V, hV, hxV, hsub⟩ :=
        isTopologicalBasis_isClopen.exists_subset_of_mem_open hx ho
      exact ⟨V, hV, hxV, hsub⟩
  choose U hU using hneigh
  have hcover : (univ : Set T) ⊆ ⋃ x : T, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, (hU x).2.1⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (hU x).1.isOpen) hcover
  let code (x : T) : Set ↥s := {j | x ∈ U j.val}
  let ι := ↥(Set.range code)
  letI : Fintype ι := Fintype.ofFinite ι
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let P (i : Fin m) : Set T := {x | code x = (e i).val}
  let C (i : Fin m) : Set X := Subtype.val '' P i
  have hclosed (i : Fin m) : IsClosed (P i) := by
    have heq : P i = ⋂ j : ↥s, (if j ∈ (e i).val then U j.val else (U j.val)ᶜ) := by
      ext x
      change code x = (e i).val ↔ _
      rw [Set.ext_iff, mem_iInter]
      apply forall_congr'
      intro j
      change (x ∈ U j.val ↔ j ∈ (e i).val) ↔ _
      by_cases hj : j ∈ (e i).val <;> simp [hj]
    rw [heq]
    apply isClosed_iInter
    intro j
    split_ifs
    · exact (hU j.val).1.isClosed
    · exact (hU j.val).1.isOpen.isClosed_compl
  refine ⟨m, C, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := (e i).property
    refine ⟨(hclosed i).isCompact.image continuous_subtype_val,
      ⟨x.val, x, hx, rfl⟩, ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have hsub (y : T) (hy : y ∈ P i) : y ∈ ball j r := by
      apply (hU j).2.2
      change code y = (e i).val at hy
      have hxj' : (⟨j, hj⟩ : ↥s) ∈ code x := hxj
      rw [hx, ← hy] at hxj'
      exact hxj'
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    change dist y z ≤ 2 * r
    have hyj : dist y j < r := mem_ball.mp (hsub y hy)
    have hzj : dist z j < r := mem_ball.mp (hsub z hz)
    linarith [dist_triangle y j z, dist_comm j z]
  · ext x
    constructor
    · intro hx
      let y : T := ⟨x, hx⟩
      obtain ⟨i, hi⟩ := e.surjective (⟨code y, y, rfl⟩ : ι)
      refine mem_iUnion.mpr ⟨i, y, ?_, rfl⟩
      change code y = (e i).val
      rw [hi]
    · intro hx
      obtain ⟨i, y, _, rfl⟩ := mem_iUnion.mp hx
      exact y.property
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hyx : y = x := Subtype.ext he
    subst y
    change code x = (e i).val at hx
    change code x = (e j).val at hy
    exact hij (e.injective (Subtype.ext (hx.symm.trans hy)))

private theorem eventually_disjoint_thickenings {X : Type*} [MetricSpace X]
    {m : ℕ} {C : Fin m → Set X} (hc : ∀ i, IsCompact (C i))
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening ε (C i)) (thickening ε (C j)) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
  obtain ⟨δ, hδ, hdis⟩ :=
    Disjoint.exists_thickenings (hd i j hij) (hc i) (hc j).isClosed
  filter_upwards [eventually_small hδ] with ε hε
  intro _
  have hsub (s : Set X) : thickening ε s ⊆ thickening δ s := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨y, hy, hxy.trans hε⟩
  exact hdis.mono (hsub _) (hsub _)

/-- A compact totally disconnected set has a partition into finitely many small compact pieces with
disjoint neighborhoods, each of them contained in a ball of radius `ε₀`. -/
theorem exists_disjoint_neighborhoods {X : Type*} [MetricSpace X] {T : Set X} (hT : IsCompact T)
    (hT' : IsTotallyDisconnected T) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (m : ℕ) (C : Fin m → Set X) (ε : ℝ), 0 < ε ∧
      (∀ i, IsCompact (C i) ∧ (C i).Nonempty ∧ diam (C i) < ε₀ / 2) ∧ T = ⋃ i, C i ∧
      (∀ i j, i ≠ j → Disjoint (thickening ε (C i)) (thickening ε (C j))) ∧
      (∀ i, ∃ z ∈ C i, thickening ε (C i) ⊆ ball z ε₀) ∧
      thickening ε T = ⋃ i, thickening ε (C i) := by
  obtain ⟨m, C, hc, hcover, hd⟩ :=
    exists_small_partition hT hT' (show 0 < ε₀ / 8 by positivity)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall := eventually_small (show 0 < ε₀ / 4 by positivity)
  have hdis := eventually_disjoint_thickenings (fun i => (hc i).1) hd
  obtain ⟨ε, hε, hlt, hsep⟩ := (hpos.and (hsmall.and hdis)).exists
  refine ⟨m, C, ε, hε, ?_, hcover, hsep, ?_, ?_⟩
  · intro i
    exact ⟨(hc i).1, (hc i).2.1, by linarith [(hc i).2.2]⟩
  · intro i
    obtain ⟨z, hz⟩ := (hc i).2.1
    refine ⟨z, hz, ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    have hyz := Metric.dist_le_diam_of_mem (hc i).1.isBounded hy hz
    apply mem_ball.mpr
    linarith [dist_triangle x y z, (hc i).2.2]
  · rw [hcover, thickening_iUnion]

private theorem exists_positive_lower_bound {R : ℕ} {a : Fin R → ℝ}
    (ha : ∀ i, 0 < a i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ a i := by
  have hp : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  have hall : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ i, b < a i :=
    Filter.eventually_all.mpr fun i => eventually_small (ha i)
  obtain ⟨b, hb, hba⟩ := (hp.and hall).exists
  exact ⟨b, hb, fun i => (hba i).le⟩

private theorem rpow_square_le {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u ^ 2) :
    ((u ^ 2 : ℕ) : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ (u : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu' : (1 : ℝ) ≤ ((u ^ 2 : ℕ) : ℝ) := by exact_mod_cast hu
  have hexp : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc
    _ ≤ ((u ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hu' hexp
    _ = Real.sqrt ((u ^ 2 : ℕ) : ℝ) := (Real.sqrt_eq_rpow _).symm
    _ = (u : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (by positivity : 0 ≤ (u : ℝ))]

private theorem count_multiples {R q k : ℕ} {a : Fin R → ℝ} {b : ℝ}
    (hb : 0 < b) (hba : ∀ i, b ≤ a i) {w : ℕ → ℝ}
    (hmono : ∀ p, 1 ≤ p → w p < w (p + 1))
    (hval : ∀ p, 1 ≤ p → ∃ (i : Fin R) (m : ℕ), w p = m * a i)
    (hq : 1 ≤ q) (hbound : w q < (k : ℝ) * b) :
    q ≤ R * k := by
  classical
  have hs : StrictMono (fun p : ℕ => w (p + 1)) := by
    apply strictMono_nat_of_lt_succ
    intro p
    exact hmono (p + 1) (by omega)
  have hchoice (p : Fin q) :
      ∃ (i : Fin R) (m : Fin k), w (p.val + 1) = (m.val : ℝ) * a i := by
    obtain ⟨i, m, hm⟩ := hval (p.val + 1) (by omega)
    have hle : w (p.val + 1) ≤ w q := by
      have hp : p.val ≤ q - 1 := by omega
      have h := hs.monotone hp
      change w (p.val + 1) ≤ w (q - 1 + 1) at h
      rwa [Nat.sub_add_cancel hq] at h
    have hmk : m < k := by
      by_contra! h
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
      have hmul : (k : ℝ) * b ≤ (m : ℝ) * a i :=
        mul_le_mul hkm (hba i) hb.le (by positivity)
      rw [hm] at hle
      exact (not_le_of_gt hbound) (hmul.trans hle)
    exact ⟨i, ⟨m, hmk⟩, hm⟩
  choose i m heq using hchoice
  let f : Fin q → Fin R × Fin k := fun p => (i p, m p)
  have hf : Function.Injective f := by
    intro x y hxy
    have hi : i x = i y := congrArg Prod.fst hxy
    have hm : m x = m y := congrArg Prod.snd hxy
    apply Fin.ext
    apply hs.injective
    change w (x.val + 1) = w (y.val + 1)
    rw [heq x, heq y, hi, hm]
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

/-- **The widths cannot be strictly increasing.**  Let `n ≥ 1` and `w 1 > 0`.  If every width `w p` is a natural
multiple of one of finitely many positive areas, then the widths do not satisfy both `w p < w (p + 1)` for all
`p ≥ 1` and the Weyl bound `w p ≤ C p ^ (1 / (n + 1))`. -/
theorem not_strictly_increasing_widths {R n : ℕ} (hn : 1 ≤ n) {a : Fin R → ℝ} (ha : ∀ i, 0 < a i)
    {C : ℝ} {w : ℕ → ℝ} (hpos : 0 < w 1) (hmono : ∀ p, 1 ≤ p → w p < w (p + 1))
    (hval : ∀ p, 1 ≤ p → ∃ (i : Fin R) (m : ℕ), w p = m * a i)
    (hweyl : ∀ p : ℕ, 1 ≤ p → w p ≤ C * (p : ℝ) ^ (1 / ((n : ℝ) + 1))) : False := by
  have hC : 0 < C := hpos.trans_le (by simpa using hweyl 1 le_rfl)
  obtain ⟨b, hb, hba⟩ := exists_positive_lower_bound ha
  obtain ⟨t, ht⟩ := exists_nat_gt (C * ((R : ℝ) + 1) / b)
  have htR : 0 < (t : ℝ) := lt_trans (by positivity) ht
  have htN : 0 < t := by exact_mod_cast htR
  let u := (R + 1) * t
  let q := u ^ 2
  have hq : 1 ≤ q := by
    change 0 < q
    dsimp only [q, u]
    positivity
  have hpow : (q : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ (u : ℝ) :=
    rpow_square_le (u := u) hn hq
  have hbound : w q < ((t ^ 2 : ℕ) : ℝ) * b := by
    calc
      w q ≤ C * (q : ℝ) ^ (1 / ((n : ℝ) + 1)) := hweyl q hq
      _ ≤ C * (u : ℝ) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = C * ((R : ℝ) + 1) * (t : ℝ) := by
        dsimp only [u]
        push_cast
        ring
      _ < ((t : ℝ) * b) * (t : ℝ) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp ht) htR
      _ = ((t ^ 2 : ℕ) : ℝ) * b := by
        push_cast
        ring
  have hcard : q ≤ R * t ^ 2 :=
    count_multiples hb hba hmono hval hq hbound
  apply (not_lt_of_ge hcard)
  dsimp only [q, u]
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)

end FreeBoundaryYau
