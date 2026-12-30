<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**The formalization is partial. Theorem 1.1 is not proved in Lean.** Lean proves Corollary 1.2 from one cited theorem, except that the existence of infinitely many walls is a premise there. It also proves the last step of the proof of Theorem 1.1 and single steps from Sections 2 to 5. Several steps of this paper's own proof of Theorem 1.1 remain assumptions.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proofs establish the listed conclusions under their stated hypotheses. | passed |
| nanoda | An independent kernel accepts the proof terms. | passed |
| Comparator | The proved theorems match the separately supplied Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_free_boundary_minimal_hypersurfaces/
<!-- LIVE-LINKS-END -->

# Free-boundary minimal hypersurfaces in Lean

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces).

## What is proved

A wall is a closed connected support of a free-boundary stationary and locally stable hypersurface with a small singular set, as defined in the introduction of the paper before Theorem 1.1. Local stability asks for a neighborhood of each point in which the regular part is two-sided. Section 2 also allows the normal double cover there. Step 1 of the proof of Theorem 2.1 explains why small neighborhoods are always two-sided, and Lean does not prove this. The manifold `M` is compact, its dimension is `n + 1` with `n ≥ 7`.

* **Corollary 1.2** (`corollary_1_2`). Let `M` be connected with nonempty boundary, nonnegative Ricci curvature and strictly mean convex boundary. Then every wall has a nonempty free boundary and no interior touching point. If `M` contains infinitely many walls, then it contains infinitely many walls of this kind. The input is the strict barrier for the distance to the boundary (`DistanceBarrier`), Lemma D.1 of Bellettini, Li, Parise and Sarnataro after Choe and Fraser, which the paper cites too. That `M` contains infinitely many walls is Theorem 1.1. Only the sentence about infinitely many walls has it as a premise.
* **No interior touching** (`touch_eq_empty`). If the boundary is strictly mean convex, no wall has an interior touching point. This part has no input. The Lean proof does not use Lemma 2.2. It shows that all touching points near a given one would be singular, and excludes them with a strict maximum principle and the small dimension of the singular set.
* **The free boundary** (`inter_boundary_eq_freeBoundary`). If the boundary is strictly mean convex, a wall meets `∂M` exactly in its free boundary. This has no input either.
* **The last step of Theorem 1.1** (`infinitelyManyWalls_of_coreWithWidths`). If finitely many walls gave the good core and the widths that Sections 2 to 5 construct, there would be a contradiction. The construction itself is assumed, in the structure `CoreWithWidths`.
* **The Lusternik-Schnirelmann inequality in the proof of Proposition 5.2** (`width_add_halfPerimeter_le`), for the widths of a Riemannian manifold with boundary as they are defined in Lean, from the divergence theorem.
* **The end of the exclusion of the uncut case in Proposition 2.9** (`uncut_case_impossible`), from the output of the min-max theorem and the Weyl bound of Liokumovich, Marques and Neves.
* Single steps from the proofs of Theorems 2.1 and 3.3, of most lemmas of Section 4 and of Proposition 5.2. The [claim map](CLAIM_MAP.tsv) has one row for each compared theorem, with its place in the paper and its inputs.

## What is assumed for Theorem 1.1

The following steps are arguments of this paper. Lean does not prove them. They stand in the hypothesis `hcore` of `infinitelyManyWalls_of_coreWithWidths`: there is a compact manifold `N` with the data `CoreWithWidths`.

* Lemma 2.3: the decomposition into walls.
* Lemma 2.4: the finite cover `N` in which the core lies.
* Proposition 2.9: the good core, with the intersection property and the area bound.
* Lemma 4.2: the limiting widths of the product ends.
* Theorem 4.5: the realization of the widths by walls, with even multiplicity on one-sided walls.
* Lemma 5.1: the area bounds.
* Proposition 5.2: the upper estimate. For the lower estimate Lean assumes the regions (`HasRegions`) and proves the estimate from them.

They rest on Theorem 3.1, the exhaustion, which is not formalized. The last rows of the [claim map](CLAIM_MAP.tsv) list the numbered statements that are not proved as printed. The inputs of Corollary 1.2 stand in its own rows.

Theorem 1.1 and Corollary 1.2 are statements for ambient dimension at least eight. For dimensions three through seven the paper cites the theorem of Zhichao Wang, and Lean contains nothing about it. The application to strictly mean convex domains in Euclidean space is not formalized as a separate statement either.

No example of a wall is constructed in Lean. The [guide](WHAT_TO_READ.md) explains the definitions and the inputs.

## How to verify

Use Lean and Mathlib 4.37.1, Python 3 and a shell with GNU core utilities. Lean is installed with [elan](https://github.com/leanprover/elan). Keep the layout of the repository and run in this directory

```sh
./scripts/check.sh
```

The command checks the recorded hashes and the list of theorems, builds the library, prints the axioms of every compared theorem with [PrintAxioms.lean](PrintAxioms.lean) and compares them with the [audit](AUDIT.md). It ends with a line `Verified ... dependency reports.` Only the three standard axioms of Lean occur. This says nothing about the hypotheses of a theorem, which stand in its statement. The [comparison of the statements](COMPARISON.md) runs separately.

Copyright (C) Dave Goel 2026–now. All rights reserved for the original Lean files, scripts and documentation. See [LICENSE](../LICENSE).
