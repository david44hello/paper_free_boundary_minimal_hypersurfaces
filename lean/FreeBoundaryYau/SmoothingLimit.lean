-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Cauchy

/-!
# The limit over the smoothings

The end of the proof of Lemma 4.2: the comparison of the widths of two fine smoothings gives a limit that does
not depend on the choice of the smoothings.
-/

@[expose] public section

open Filter Topology Set

namespace FreeBoundaryYau

/-- **The Cauchy criterion for the product widths** (end of the proof of Lemma 4.2).  Let `w i ∈ [0, B]` be the
`p`-width for the smoothing `i`, and let the filter `l` stand for finer and finer smoothings.  Suppose that for
every small `r` and every `ε > 0` any two sufficiently fine smoothings satisfy
`w j ≤ (1 + ε) w i + C (r ^ (7 - α) + T r ^ (6 - α))`, `α < 6`, as the gluing estimate gives.  Then `w` converges
along `l`, so the limit is the same for all sequences of finer and finer smoothings. -/
theorem exists_limit_of_comparison {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℝ} {B C T α r₀ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwB : ∀ i, w i ≤ B) (hα : α < 6) (hr₀ : 0 < r₀)
    (h : ∀ r ∈ Ioo 0 r₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in l ×ˢ l,
      w q.2 ≤ (1 + ε) * w q.1 + C * (r ^ (7 - α) + T * r ^ (6 - α))) :
    ∃ b ∈ Icc 0 B, Tendsto w l (𝓝 b) := by
  obtain ⟨i₀⟩ : Nonempty ι := l.nonempty_of_neBot
  have hB : 0 ≤ B := (hw0 i₀).trans (hwB i₀)
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in l ×ˢ l, w q.2 < w q.1 + δ := by
    intro δ hδ
    have hpow : Tendsto (fun r : ℝ => C * (r ^ (7 - α) + T * r ^ (6 - α))) (𝓝[>] 0) (𝓝 0) := by
      have h7 : Tendsto (fun r : ℝ => r ^ (7 - α)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (7 - α) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h6 : Tendsto (fun r : ℝ => r ^ (6 - α)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (6 - α) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using (h7.add (h6.const_mul T)).const_mul C
    obtain ⟨r, hr1, hr2⟩ := ((hpow.eventually_lt_const (half_pos hδ)).and
      (Ioo_mem_nhdsGT hr₀)).exists
    have hε : 0 < δ / (2 * (B + 1)) := by positivity
    filter_upwards [h r hr2 _ hε] with q hq
    have h1 : δ / (2 * (B + 1)) * w q.1 ≤ δ / 2 := by
      calc δ / (2 * (B + 1)) * w q.1 ≤ δ / (2 * (B + 1)) * (B + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            linarith [hwB q.1]
        _ = δ / 2 := by field_simp
    nlinarith
  have hc : Cauchy (map w l) := by
    rw [cauchy_map_iff]
    refine ⟨inferInstance, ?_⟩
    rw [Metric.uniformity_basis_dist.tendsto_right_iff]
    intro δ hδ
    have h1 := hsmall δ hδ
    have h2 := eventually_swap_iff.1 h1
    filter_upwards [h1, h2] with q hq1 hq2
    simp only [Prod.fst_swap, Prod.snd_swap] at hq2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨b, hb⟩ := CompleteSpace.complete hc
  refine ⟨b, ⟨ge_of_tendsto' hb hw0, le_of_tendsto' hb hwB⟩, hb⟩

end FreeBoundaryYau
