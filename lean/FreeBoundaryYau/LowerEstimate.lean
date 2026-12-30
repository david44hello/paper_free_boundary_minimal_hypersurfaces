-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeBoundaryYau.Defs
public import FreeBoundaryYau.Widths
public import FreeBoundaryYau.VolumeFinite

/-!
# The lower estimate of Proposition 5.2 in the limit

The estimate `b_{p + 1}(c) - b_p(c) ≥ A_c` follows from the Lusternik-Schnirelmann inequality if there are
manifolds with two disjoint regions, such that the widths of the first region come close to `b_p(c)`, the
half-volume perimeter of the second region comes close to `A_c`, and the widths of the whole manifold come
close to `b_{p + 1}(c)`.  In the paper the manifold is `P_i(T + 2 + T')` with a smooth metric close to the
joined one, the first region is `P_i(T)` and the second one is the cylinder `R_i`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff ENNReal

noncomputable section

namespace FreeBoundaryYau

theorem HasRegions.add_le {n p : ℕ} {w j c : ℝ} (h : HasRegions n p w j c) (hp : 1 ≤ p) :
    w + j ≤ c := by
  obtain ⟨hc, Q, _, _, _, _, _, _, _, _, U, U₁, U₂, h0, h1, h2, h1U, h2U, hd, hfin, hdiv, hw, hj, hwc⟩ := h
  have := isFiniteMeasureOnCompacts_volume (n := n) (M := Q)
  have h3 := (add_le_add (hw hp) hj).trans
    ((width_add_halfPerimeter_le hp h0 h1 h2 h1U h2U hd hfin hdiv).trans hwc)
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 (ENNReal.ofReal_add_le.trans h3)

theorem HasRegions.le {n : ℕ} {w j c : ℝ} (h : HasRegions n 0 w j c) : j ≤ c := by
  obtain ⟨hc, Q, _, _, _, _, _, _, _, _, U, U₁, U₂, h0, -, h2, -, h2U, -, hfin, -, -, hj, hwc⟩ := h
  have := isFiniteMeasureOnCompacts_volume (n := n) (M := Q)
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 (hj.trans ((halfPerimeter_le_width h0 h2 h2U hfin 0).trans hwc))

/-- **The lower estimate of Proposition 5.2**, from the regions.  In the paper `A` is the largest area `A_c` of a
component of `reg Γ_c` and `b p` is the limiting product width `b_p(c)`.  Here they are numbers with `b 0 = 0`
such that the regions `HasRegions` exist for every `p` and every error `δ > 0`. -/
theorem lower_estimate {n : ℕ} {A : ℝ} {b : ℕ → ℝ} (hb0 : b 0 = 0)
    (h : ∀ p, ∀ δ > 0, HasRegions n p (b p - δ) (A - δ) (b (p + 1) + δ)) (p : ℕ) :
    A ≤ b (p + 1) - b p := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := h p (ε / 3) (by positivity)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · linarith [h1.le]
  · linarith [h1.add_le hp]

end FreeBoundaryYau
