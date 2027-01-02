# The Free-Boundary Version of Yau's (1982) Conjecture Holds with Optimal Regularity in Dimensions Three and Higher

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2027-01-02)  
**Permanent record:** https://mathpreprints.org/WVHGW.VGHGF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25888987  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25779234  
**Hexagon Math:** https://hexagonmath.org/2612.13152

## Abstract

We prove that every compact smooth manifold with nonempty boundary of dimension D ≥ 8, with any smooth Riemannian metric, contains infinitely many distinct connected free-boundary minimal hypersurfaces of optimal regularity: each is the support of a multiplicity-one free-boundary stationary integral (D-1)-varifold, locally free-boundary scalar stable on its regular part and smoothly (almost properly) embedded up to the boundary outside a closed singular set of Hausdorff dimension at most D - 8 (discrete when D = 8). Together with Wang's theorem in dimensions three through seven, this settles the free-boundary version of Yau's conjecture with optimal regularity for every smooth metric in dimensions three and higher. In general the free boundary may be empty and interior touching with the ambient boundary may occur; in dimensions D ≥ 8, if the manifold is connected with nonnegative Ricci curvature and strictly mean-convex boundary (with respect to the inward normal)—for instance, the closure of any smooth strictly mean-convex bounded domain in Euclidean ℝ^D (D ≥ 8)—every nonempty such hypersurface has nonempty free boundary and no interior touching. The proof combines a crossing-parity cover, a free-boundary singular maximum principle, stable free-boundary constant mean curvature compactness, parity-cover avoidance, and two-stage warped ends.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/tree/main/lean (checked with Lean 4, lake comparator, and nanoda 0.4.32).

The formalization is partial. Theorem 1.1 is not proved in Lean. Across 102 compared statements with no custom axioms (66 unconditional and 36 conditional), Lean proves Corollary 1.2 from one cited result (`DistanceBarrier`, from the proof of Lemma D.1 of Bellettini, Li, Parise, and Sarnataro after Choe and Fraser), with the existence of infinitely many walls (Theorem 1.1) as a premise only for the infinitude clause; the no-interior-touching and free-boundary properties (`touch_eq_empty` and `inter_boundary_eq_freeBoundary`) are proved unconditionally. Lean also proves unconditionally the divergence theorem (`integral_divergence_eq_zero`, removing it as an input from `width_add_halfPerimeter_le`, `perimeter_le_of_compl`, and `HasRegions`), local continuous unit normals on regular parts of minimal hypersurfaces (`exists_local_normal`), a topological `2^k`-sheeted parity cover (`exists_parity_cover`), one-sidedness at common regular points (`liesOnOneSide_of_reg`), the final counting step of Theorem 1.1 (`infinitelyManyWalls_of_coreWithWidths`, given `CoreWithWidths`), and single steps from Sections 2 to 5, while seven steps of this paper's own proof of Theorem 1.1 remain assumptions inside `CoreWithWidths` (Lemmas 2.3, 2.4, 4.2, 5.1, Propositions 2.7 and 5.2, and Theorem 4.5, resting on unformalized Theorem 3.1). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full item-by-item map (files inside `lean/` keep version 1 numbering, where version 2 Remark A.1, Lemma A.2, Lemma 2.6, and Proposition 2.7 were version 1 Remark 2.6, Lemma 2.7, Lemma 2.8, and Proposition 2.9, and list the 27 unformalized version 1 items; the new Section 6 Conjectures 6.1–6.3 and Open Question 6.4 in version 2 are also not formalized).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_free_boundary_minimal_hypersurfaces/

## Contents

- `paper/free_boundary_minimal_hypersurfaces_v2.pdf`: the paper (v2, 131 pages).
- `paper/free_boundary_minimal_hypersurfaces_v2.tex`: its LaTeX source.
- `paper/fig1_before_after.pdf, paper/fig2_mechanism.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 05:35:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982268** (`2026-12-30 06:06:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-02 04:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982716** (`2027-01-02 05:17:31 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (90 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 11:41:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982302** (`2026-12-30 11:55:49 UTC`)
- **`lean_v1_2`** — [`timestamps/lean_v1_2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1_2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1_2/SHA256SUMS.txt`](https://github.com/david44hello/paper_free_boundary_minimal_hypersurfaces/blob/main/timestamps/lean_v1_2/SHA256SUMS.txt) (114 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 17:21:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982337** (`2026-12-30 18:18:21 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
