# The Free-Boundary Version of Yau's (1982) Conjecture Holds with Optimal Regularity in Every Ambient Dimension at Least Three

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/WVHGW.VGHGF  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25779235  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25779234

## Abstract

We prove that every compact smooth manifold with nonempty boundary, of dimension D ≥ 8 and with an arbitrary smooth Riemannian metric, contains infinitely many distinct connected free-boundary minimal hypersurfaces. Each is smoothly embedded outside a closed singular set of Hausdorff dimension at most D - 8, discrete when D = 8. Its regular interior has zero mean curvature, its regular boundary meets the ambient boundary orthogonally, and its regular part is locally free-boundary stable. This is the optimal regularity bound for the class under consideration. In dimensions three through seven the corresponding theorem, without singular sets, is due to Zhichao Wang. Hence the free-boundary version of Yau's conjecture holds for every smooth metric on a compact manifold with nonempty boundary in every dimension at least three, with singular sets of dimension at most D - 8 allowed from dimension eight on. No curvature, convexity, or genericity assumption is made, and in general a hypersurface may have empty boundary. If the manifold is connected, has nonnegative Ricci curvature and has strictly mean-convex boundary, then each hypersurface meets the ambient boundary exactly in its nonempty free boundary, the closure of its regular boundary. This applies to every smooth strictly mean-convex bounded domain in ℝ^D. The proof is by contradiction. It follows the scheme of our earlier work on closed manifolds of dimension at least nine, which goes back to Song's cylindrical ends and counting argument, and it uses the theory of Bellettini, Li, Parise, and Sarnataro for stable free-boundary minimal hypersurfaces, whose compactness arguments we adapt to the constant-mean-curvature regimes needed here. The new ingredients include a maximum principle for two stable hypersurfaces that may both be singular at a common boundary point, a way to cut a manifold in one step along possibly singular hypersurfaces that touch its boundary, and a detailed proof of regularity and stability up to the boundary for the hypersurfaces that realize the min-max widths.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/tree/main/lean (checked with Lean 4, lake comparator, and nanoda 0.4.32).

The formalization is partial. Theorem 1.1 is not proved in Lean. Across 102 compared statements with no custom axioms (66 unconditional and 36 conditional), Lean proves Corollary 1.2 from one cited result (`DistanceBarrier`, from the proof of Lemma D.1 of Bellettini, Li, Parise, and Sarnataro after Choe and Fraser), with the existence of infinitely many walls (Theorem 1.1) as a premise only for the infinitude clause; the no-interior-touching and free-boundary properties (`touch_eq_empty` and `inter_boundary_eq_freeBoundary`) are proved unconditionally. Lean also proves unconditionally the divergence theorem (`integral_divergence_eq_zero`, removing it as an input from `width_add_halfPerimeter_le`, `perimeter_le_of_compl`, and `HasRegions`), local continuous unit normals on regular parts of minimal hypersurfaces (`exists_local_normal`), a topological `2^k`-sheeted parity cover (`exists_parity_cover`), one-sidedness at common regular points (`liesOnOneSide_of_reg`), the final counting step of Theorem 1.1 (`infinitelyManyWalls_of_coreWithWidths`, given `CoreWithWidths`), and single steps from Sections 2 to 5, while seven steps of this paper's own proof of Theorem 1.1 remain assumptions inside `CoreWithWidths` (Lemmas 2.3, 2.4, 4.2, 5.1, Propositions 2.9 and 5.2, and Theorem 4.5, resting on unformalized Theorem 3.1). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full item-by-item map, including the 27 unformalized statements.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_free_boundary_minimal_hypersurfaces/

## Contents

- `paper/free_boundary_minimal_hypersurfaces_v1.pdf`: the paper (v1, 125 pages).
- `paper/free_boundary_minimal_hypersurfaces_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (partial).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The original Lean 4 files, verification scripts, and documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- External dependencies (Lean 4 and Mathlib) retain their own terms; see [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 05:35:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982268** (`2026-12-30 06:06:22 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (90 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 11:41:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982302** (`2026-12-30 11:55:49 UTC`)
- **`lean_v1_2`** — [`timestamps/lean_v1_2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1_2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1_2/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1_2/SHA256SUMS.txt) (114 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 17:21:47 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-30 17:21 UTC` (awaiting Bitcoin block confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
