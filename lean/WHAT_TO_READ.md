# What to read

Theorem numbers as in version 1 of the paper. The line numbers in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) refer to its TeX source.

The comments in the library and the notes in the claim map are short descriptions. They name the main hypotheses, and not always each condition of measurability, integrability, sign or smoothness. What is proved is the Lean statement below the comment.

## Order of reading

1. [Defs.lean](FreeBoundaryYau/Defs.lean): all definitions behind the compared theorems.
2. [Paper/Statements.lean](FreeBoundaryYau/Paper/Statements.lean): Corollary 1.2 and the last step of Theorem 1.1.
3. [CLAIM_MAP.tsv](CLAIM_MAP.tsv): one row for each compared theorem, and then the numbered statements of the paper that are not proved as printed.
4. [RegistryChallenge.lean](RegistryChallenge.lean): the same definitions and all compared statements in one file, with open proofs. It imports only Mathlib.

## The definitions

* **The manifold.** `M` is a smooth manifold modelled on the Euclidean half space of dimension `n + 1`, with a smooth Riemannian metric whose distance is the distance of `M` (`IsRiemannianManifold`). The covariant derivative is Mathlib's Levi-Civita connection. Areas and volumes are Hausdorff measures with the Euclidean normalization. `VolumeFinite.lean` proves that the volume is finite on compact sets.
* **Walls** (`IsWall`). A wall is a nonempty closed connected set `S` of finite area, with positive area near each of its points. Its regular part consists of the points near which `S` is a smoothly embedded minimal hypersurface, without boundary (it may touch `∂M`) or with boundary in `∂M` that it meets orthogonally. The first variation is the integral of the divergence along the tangent planes over the regular part. It vanishes on all `C¹` fields that are tangent to `∂M` along `∂M`. The singular set has Hausdorff dimension at most `n - 7`, is discrete for `n = 7` and empty for `n < 7`. Stability is the second variation inequality for Lipschitz functions with compact support in the regular part, near every point. Near every point the regular part has a unit normal, as in the definition of local stability in the introduction of the paper. So these are (W1) and the two-sided case of (W2) in Section 2, for a support with multiplicity one. (W2) also allows the normal double cover. Step 1 of the proof of Theorem 2.1 explains why the regular part is two-sided in small balls, and Lean does not prove this. Lean has no general theory of varifolds, and none is used.
* **Free boundary and touching points.** The free boundary is the closure of the regular boundary points. An interior touching point is a point of `S` on `∂M` outside the free boundary.
* **Perimeter** (`perimeter`). The relative perimeter of a measurable set in an open set `U` is the supremum of the integrals of the divergence over smooth fields of length at most one, with compact support in the part of `U` in the interior of `M`. So `∂M` does not count, as in the paper.
* **Widths** (`width`). A sweepout is a family of sets over the double cover of a parameter space. Opposite points have complementary sets, the family is continuous in volume, and there is no concentration of mass. This is the description of relative cycles by phases in Section 4.2. The condition that the `p`-th power of the class of the double cover is not zero is written with Alexander-Spanier cochains modulo 2 (`CupPowerVanishes`). Two things differ from the paper. The parameter spaces are all compact metric spaces with a free involution and not only cubical complexes, and the families are continuous in volume and not in the mass norm. Lean does not prove that this gives the same numbers. The definitions of `width` and `IsSweepout` are used for `p ≥ 1`.

## The inputs

* The conclusion of Theorem 1.1 (`InfinitelyManyWalls`) is the premise of the last sentence of Corollary 1.2. Lean does not prove it.
* `DistanceBarrier`, for Corollary 1.2: near every interior point there is a smooth function above the distance to the boundary that agrees with it at the point, has a gradient of length one and has negative Laplacian `div (grad u) < 0` there. It needs a connected manifold with nonempty strictly mean convex boundary and nonnegative Ricci curvature. Source: Bellettini, Li, Parise and Sarnataro, Lemma D.1, after Choe and Fraser, Lemmas 2.1 and 2.2.
* `DivergenceTheoremOn`, for the inequality of the widths: the integral of the divergence of a smooth field with compact support in the interior is zero. This is a standard fact that Mathlib does not have for Riemannian manifolds.
* `CoreWithWidths`, for the last step of Theorem 1.1: the output of Sections 2 to 5. These are arguments of the paper itself. Nobody should read this theorem as a proof of Theorem 1.1.
* `HasRegions`, a field of `CoreWithWidths`: for every `δ` there is a manifold, an open set `U` in it with `ω_{p+1}(U) ≤ b_{p+1} + δ`, and two disjoint parts of `U` with `ω_p(U₁) ≥ b_p - δ` and `J(U₂) ≥ A - δ`. The divergence theorem holds in `U₁`, and `U₂` has finite volume. The lower estimate of Proposition 5.2 is proved from this.
* In `uncut_case_impossible`: the region has finite positive volume, every width is a positive integer multiple of the area of one of finitely many walls, the Weyl bound holds, and almost minimal sweepouts come close to a compact totally disconnected set of phases that contains with a phase also its complement. The statements about the values and about the sweepouts are the output of Lemmas 2.3, 4.3 and 4.4 of the paper. The Weyl bound is due to Liokumovich, Marques and Neves.
* The other theorems with the class PROVED GIVEN take an inequality or an identity that the paper derives before the step in question, for example a differential inequality for the volume of a minimizer. The claim map names it.

No example of a wall is constructed in Lean, and no example satisfies all fields of `CoreWithWidths`: by the theorem itself there is none. For the class of the double cover, `not_cupPowerVanishes_one` shows that it is not zero when the total space is connected. No sweepout is constructed.

## Corollary 1.2

[Corollary.lean](FreeBoundaryYau/Corollary.lean) contains the two halves.

* *No interior touching.* The proof in Lean differs from the paper, which first proves in Lemma 2.2 that touching points are regular. In Lean, [Touching.lean](FreeBoundaryYau/Touching.lean) proves the strict maximum principle with one test field, after White. The field points into the manifold at the boundary, and the integral of its divergence over the wall would be negative if the wall touched the boundary. [Potential.lean](FreeBoundaryYau/Potential.lean) and [Kernel.lean](FreeBoundaryYau/Kernel.lean) add small kernels that take care of singular points, and [SingularTouch.lean](FreeBoundaryYau/SingularTouch.lean) puts this together.
* *Nonempty free boundary.* If the free boundary were empty, the wall would be a closed set in the interior, and the point nearest to the boundary contradicts the barrier.

## Widths

[CupPower.lean](FreeBoundaryYau/CupPower.lean) proves the cup product step: if a compact metric space is the union of a closed invariant set where the `p`-th power vanishes, `p ≥ 1`, and an open invariant set over which the double cover is trivial, then the next power vanishes on the space. [Perimeter.lean](FreeBoundaryYau/Perimeter.lean) proves superadditivity and lower semicontinuity. [Widths.lean](FreeBoundaryYau/Widths.lean) proves the Lusternik-Schnirelmann inequality, [LowerEstimate.lean](FreeBoundaryYau/LowerEstimate.lean) passes to the limiting widths, and [UncutCase.lean](FreeBoundaryYau/UncutCase.lean) shows that consecutive widths of a region with finite positive volume differ, if the first of them is finite and almost minimal sweepouts come close to a compact totally disconnected set of phases that contains with a phase also its complement.

## Single steps

The other files prove steps of the arguments, mostly analysis in one or several real variables, measure theory and linear algebra. They do not add up to the lemma in which they stand. The claim map gives the place of each. Some of them are stated in a model situation, for instance in coordinates of a collar or for functions on a measure space, and the reduction of the step in the paper to this situation is not formalized.

## The checks

Lean's own kernel checks every proof when the library is built. nanoda is a second kernel, written independently. Comparator checks that the proved theorems have exactly the statements of `RegistryChallenge.lean`. [COMPARISON.md](COMPARISON.md) gives the commands. [AUDIT.md](AUDIT.md) lists the axioms of each compared theorem.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
