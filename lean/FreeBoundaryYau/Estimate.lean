-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Linear algebra for the maximum principle
-/

@[expose] public section

open Filter Topology Module

namespace FreeBoundaryYau

private theorem trace_orthonormal_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (T : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E T = ∑ i, inner ℝ (T (b i)) (b i) := by
  classical
  calc
    _ = ∑ i, inner ℝ (b i) (T (b i)) := by
      apply LinearMap.trace_eq_sum_inner
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact real_inner_comm _ _

/-- The trace of `T` over the hyperplane orthogonal to the unit vector `ν` is the full trace minus
`⟨T ν, ν⟩`. -/
theorem sum_inner_hyperplane {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (T : E →ₗ[ℝ] E) (e : OrthonormalBasis ι ℝ E)
    (Q : Submodule ℝ E) {ν : E} (hν : ‖ν‖ = 1) (hQ : ∀ v ∈ Q, inner ℝ ν v = 0)
    (hfin : finrank ℝ Q + 1 = finrank ℝ E) :
    ∑ i, inner ℝ (T (stdOrthonormalBasis ℝ Q i : E)) (stdOrthonormalBasis ℝ Q i : E) =
      ∑ i, inner ℝ (T (e i)) (e i) - inner ℝ (T ν) ν := by
  classical
  let q := stdOrthonormalBasis ℝ Q
  let f : Option (Fin (finrank ℝ Q)) → E
    | none => ν
    | some i => (q i : E)
  have hf : Orthonormal ℝ f := by
    constructor
    · intro i
      cases i with
      | none => exact hν
      | some i => exact q.orthonormal.1 i
    · intro i j hij
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hQ _ (q j).property
      | some i =>
        cases j with
        | none =>
          rw [real_inner_comm]
          exact hQ _ (q i).property
        | some j =>
          have hij' : i ≠ j := fun h => hij (congrArg some h)
          exact q.orthonormal.2 hij'
  have hcard : Fintype.card (Option (Fin (finrank ℝ Q))) = finrank ℝ E := by
    simpa using hfin
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    first
    | exact hf.linearIndependent.span_eq_top_of_card_eq_finrank hcard
    | apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hf.linearIndependent]
      exact hcard
  have ht : LinearMap.trace ℝ E T = ∑ i, inner ℝ (T (f i)) (f i) := by
    simpa only [OrthonormalBasis.coe_mk] using
      trace_orthonormal_sum T (OrthonormalBasis.mk hf hspan.ge)
  rw [← trace_orthonormal_sum T e, ht, Fintype.sum_option]
  dsimp only [f, q]
  ring

/-- The quadratic form of `T` in the coordinates of an orthonormal basis. -/
theorem inner_map_self_eq_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (T : E →ₗ[ℝ] E) (e : OrthonormalBasis ι ℝ E) (ν : E) :
    inner ℝ (T ν) ν = ∑ i, ∑ j, inner ℝ (e i) ν * inner ℝ (e j) ν * inner ℝ (T (e i)) (e j) := by
  calc
    _ = inner ℝ (T (∑ i, inner ℝ (e i) ν • e i))
        (∑ j, inner ℝ (e j) ν • e j) := by
      rw [e.sum_repr' ν]
    _ = _ := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [inner_smul_left, inner_smul_right, mul_assoc] <;> ring

private lemma sq_le_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) :
    u i ^ 2 ≤ ∑ j, u j ^ 2 := by
  exact Finset.single_le_sum (f := fun j => u j ^ 2)
    (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)

private lemma residual_sum_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hv : ∑ i, v i ^ 2 = 1) :
    (∑ i, (u i - (∑ j, u j * v j) * v i) ^ 2) =
      (∑ i, u i ^ 2) - (∑ i, u i * v i) ^ 2 := by
  let d := ∑ i, u i * v i
  calc
    _ = ∑ i, (u i ^ 2 - (2 * d) * (u i * v i) + d ^ 2 * v i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [d]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hv]
      dsimp only [d]
      ring

private lemma sum_continuousAt_real {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {x : X} {f : ι → X → ℝ} (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x := by
  classical
  suffices h : ∀ s : Finset ι, ContinuousAt (fun y => ∑ i ∈ s, f i y) x from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma compact_unit_vectors {ι : Type*} [Fintype ι] :
    IsCompact {v : ι → ℝ | ∑ i, v i ^ 2 = 1} := by
  have hcont : Continuous (fun v : ι → ℝ => ∑ i, v i ^ 2) := by
    fun_prop
  have hclosed : IsClosed {v : ι → ℝ | ∑ i, v i ^ 2 = 1} :=
    isClosed_eq hcont continuous_const
  have hbox : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hbox.of_isClosed_subset hclosed
  intro v hv i _
  have hi : v i ^ 2 ≤ 1 := (sq_le_sum_sq v i).trans_eq hv
  constructor
  · nlinarith [sq_nonneg (v i + 1)]
  · nlinarith [sq_nonneg (v i - 1)]

private lemma uniform_compact_bound {Y V : Type*} [TopologicalSpace Y]
    [TopologicalSpace V] {x : Y} {K : Set V} (hK : IsCompact K)
    (F G : Y → V → ℝ) (c : ℝ)
    (hF : ∀ v, ContinuousAt (fun p : Y × V => F p.1 p.2) (x, v))
    (hG : ∀ v, ContinuousAt (fun p : Y × V => G p.1 p.2) (x, v))
    (hG0 : ∀ y, ∀ v ∈ K, 0 ≤ G y v)
    (hzero : ∀ v ∈ K, G x v = 0 → F x v < -c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ v ∈ K, F y v ≤ -c + C * G y v := by
  classical
  have hcoeff : ∀ v ∈ K, ∃ b : ℝ, 0 ≤ b ∧ F x v < -c + b * G x v := by
    intro v hv
    rcases (hG0 x v hv).eq_or_lt with he | hg
    · refine ⟨0, le_rfl, ?_⟩
      simpa using hzero v hv he.symm
    · let b := (F x v + c + 1) / G x v
      have hb : b * G x v = F x v + c + 1 :=
        div_mul_cancel₀ _ hg.ne'
      have hle := mul_le_mul_of_nonneg_right (le_max_left b 0) hg.le
      refine ⟨max b 0, le_max_right _ _, ?_⟩
      linarith only [hb, hle]
  have hlocal : ∀ v : K, ∃ b : ℝ, ∃ S : Set V,
      0 ≤ b ∧ IsOpen S ∧ v.val ∈ S ∧
        ∀ᶠ y in 𝓝 x, ∀ w ∈ S, F y w ≤ -c + b * G y w := by
    intro v
    obtain ⟨b, hb, hlt⟩ := hcoeff v.val v.property
    have hright : ContinuousAt (fun p : Y × V => -c + b * G p.1 p.2) (x, v.val) :=
      continuousAt_const.add (continuousAt_const.mul (hG v.val))
    have hcont : ContinuousAt
        (fun p : Y × V => -c + b * G p.1 p.2 - F p.1 p.2) (x, v.val) :=
      hright.sub (hF v.val)
    have hpos : ∀ᶠ t in 𝓝 (-c + b * G x v.val - F x v.val), 0 < t :=
      Ioi_mem_nhds (sub_pos.mpr hlt)
    have he : {p : Y × V | 0 < -c + b * G p.1 p.2 - F p.1 p.2} ∈
        𝓝 (x, v.val) :=
      hcont.tendsto.eventually hpos
    rw [nhds_prod_eq] at he
    obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp he
    obtain ⟨S, hSW, hS, hvS⟩ := mem_nhds_iff.mp hW
    refine ⟨b, S, hb, hS, hvS, ?_⟩
    filter_upwards [hU] with y hy
    intro w hw
    have hmem : (y, w) ∈ U ×ˢ W := ⟨hy, hSW hw⟩
    have hp : 0 < -c + b * G y w - F y w := hUW hmem
    exact (sub_pos.mp hp).le
  choose b S hb hS hmem hbound using hlocal
  have hcover : K ⊆ ⋃ v : K, S v := by
    intro v hv
    exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hmem ⟨v, hv⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover S hS hcover
  refine ⟨∑ i ∈ s, b i, Finset.sum_nonneg (fun i _ => hb i), ?_⟩
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : ↥s, ∀ w ∈ S i.val,
      F y w ≤ -c + b i.val * G y w :=
    Filter.eventually_all.mpr fun i => hbound i.val
  filter_upwards [hall] with y hy
  intro v hv
  obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.mp (hs hv)
  have hle : b i ≤ ∑ j ∈ s, b j :=
    Finset.single_le_sum (f := b) (fun j _ => hb j) hi
  exact (hy ⟨i, hi⟩ v hvi).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hle (hG0 y v hv)))

/-- Let `a` be a matrix and `z` a nonzero vector that depend continuously on `y` at `x`.  If the
trace of `a x` over the hyperplane orthogonal to `z x` is negative, then for `y` near `x` and all
unit vectors `ν` the trace of `a y` over the hyperplane orthogonal to `ν` is at most
`-c + C |z y - ⟨z y, ν⟩ ν|²`, with constants `c > 0` and `C ≥ 0`. -/
theorem exists_trace_bound {Y ι : Type*} [TopologicalSpace Y] [Fintype ι] {x : Y}
    {a : Y → ι → ι → ℝ} {z : Y → ι → ℝ} (ha : ∀ i j, ContinuousAt (fun y => a y i j) x)
    (hz : ∀ i, ContinuousAt (fun y => z y i) x) (hz0 : z x ≠ 0)
    (hneg : (∑ i, z x i ^ 2) * ∑ i, a x i i - ∑ i, ∑ j, z x i * z x j * a x i j < 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ ν : ι → ℝ, ∑ i, ν i ^ 2 = 1 →
      ∑ i, a y i i - ∑ i, ∑ j, ν i * ν j * a y i j ≤
        -c + C * (∑ i, z y i ^ 2 - (∑ i, z y i * ν i) ^ 2) := by
  classical
  let K : Set (ι → ℝ) := {v | ∑ i, v i ^ 2 = 1}
  let F : Y → (ι → ℝ) → ℝ := fun y v =>
    (∑ i, a y i i) - ∑ i, ∑ j, v i * v j * a y i j
  let G : Y → (ι → ℝ) → ℝ := fun y v =>
    (∑ i, z y i ^ 2) - (∑ i, z y i * v i) ^ 2
  let Z := ∑ i, z x i ^ 2
  let A := ∑ i, a x i i
  let B := ∑ i, ∑ j, z x i * z x j * a x i j
  have hZ : 0 < Z := by
    apply lt_of_not_ge
    intro h
    apply hz0
    funext i
    change z x i = 0
    by_contra hi
    exact (not_lt_of_ge ((sq_le_sum_sq (z x) i).trans h)) (sq_pos_of_ne_zero hi)
  have hn : Z * A - B < 0 := hneg
  let c := (B - Z * A) / (2 * Z)
  have h2Z : 0 < 2 * Z := by linarith only [hZ]
  have hc : 0 < c := div_pos (by linarith only [hn]) h2Z
  have hcZ : c * (2 * Z) = B - Z * A := div_mul_cancel₀ _ h2Z.ne'
  have hgap : Z * A - B < -c * Z := by
    linarith only [hn, hcZ]
  have hK : IsCompact K := compact_unit_vectors
  have hG0 : ∀ y, ∀ v ∈ K, 0 ≤ G y v := by
    intro y v hv
    dsimp only [G]
    rw [← residual_sum_sq (z y) v hv]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hzero : ∀ v ∈ K, G x v = 0 → F x v < -c := by
    intro v hv hg
    let d := ∑ i, z x i * v i
    have hd : Z = d ^ 2 := sub_eq_zero.mp hg
    have hsum : ∑ i, (z x i - d * v i) ^ 2 = 0 :=
      (residual_sum_sq (z x) v hv).trans hg
    have hzv : ∀ i, z x i = d * v i := by
      intro i
      have hle : (z x i - d * v i) ^ 2 ≤ 0 :=
        (sq_le_sum_sq (fun j => z x j - d * v j) i).trans_eq hsum
      by_contra hi
      exact (not_lt_of_ge hle) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
    have hB : B = Z * ∑ i, ∑ j, v i * v j * a x i j := by
      dsimp only [B]
      rw [hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hzv i, hzv j]
      ring
    have hscaled : F x v * Z = Z * A - B := by
      rw [hB]
      dsimp only [F, A]
      ring
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hgap) ((mul_le_mul_of_nonneg_right h hZ.le).trans_eq hscaled)
  have hfst (v : ι → ℝ) :
      ContinuousAt (fun p : Y × (ι → ℝ) => p.1) (x, v) :=
    continuous_fst.continuousAt
  have ha' (v : ι → ℝ) (i j : ι) :
      ContinuousAt (fun p : Y × (ι → ℝ) => a p.1 i j) (x, v) := by
    have h := (ha i j).tendsto.comp (hfst v).tendsto
    exact h
  have hz' (v : ι → ℝ) (i : ι) :
      ContinuousAt (fun p : Y × (ι → ℝ) => z p.1 i) (x, v) := by
    have h := (hz i).tendsto.comp (hfst v).tendsto
    exact h
  have hv' (v : ι → ℝ) (i : ι) :
      ContinuousAt (fun p : Y × (ι → ℝ) => p.2 i) (x, v) := by
    fun_prop
  have hF : ∀ v, ContinuousAt (fun p : Y × (ι → ℝ) => F p.1 p.2) (x, v) := by
    intro v
    dsimp only [F]
    apply ContinuousAt.sub
    · apply sum_continuousAt_real
      intro i
      exact ha' v i i
    · apply sum_continuousAt_real
      intro i
      apply sum_continuousAt_real
      intro j
      exact ((hv' v i).mul (hv' v j)).mul (ha' v i j)
  have hG : ∀ v, ContinuousAt (fun p : Y × (ι → ℝ) => G p.1 p.2) (x, v) := by
    intro v
    dsimp only [G]
    apply ContinuousAt.sub
    · apply sum_continuousAt_real
      intro i
      exact (hz' v i).pow 2
    · apply ContinuousAt.pow
      apply sum_continuousAt_real
      intro i
      exact (hz' v i).mul (hv' v i)
  obtain ⟨C, hC, hbound⟩ :=
    uniform_compact_bound hK F G c hF hG hG0 hzero
  exact ⟨c, C, hc, hC, hbound⟩

end FreeBoundaryYau
