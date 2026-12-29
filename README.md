# Collision-Free Chaos Around Both Primaries for Almost Every Mass–Energy Pair Just Above L1 in the Planar Circular Restricted Three-Body Problem

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/QFZSD.FFNHV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25741558  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25741557

## Abstract

Two massive bodies, the primaries, move on circles, and a third body of negligible mass moves in their plane. When its energy passes the first critical value, that of the Lagrange point L1 between them, the regions around the two primaries join through a narrow neck, and an unstable periodic orbit, the Lyapunov orbit, sits in this neck. For every mass ratio and energies just above the critical value, Liu and Salomão proved that each side of the neck contains infinitely many collision-free transverse homoclinic orbits, and with them a horseshoe, provided that the stable and unstable branches of the Lyapunov orbit on that side do not coincide. We show that this condition holds on both sides for almost every pair of mass ratio and energy in an open band that adjoins the whole critical curve. Outside a proper, relatively closed, real-analytic subset of the band, each side contains infinitely many collision-free transverse homoclinic orbits and a compact collision-free invariant set of positive topological entropy. Except at a locally finite set of mass ratios, the possible exceptional energies are discrete inside the band. The proof recognizes coincidence of the two branches by a local analytic test on a compact family of finite trajectory segments, although the branches themselves may make arbitrarily long returns.

## Lean 4 Source

Lean 4 source: https://github.com/david44hello/paper_lagrange_neck_horseshoes/tree/main/lean

Theorem numbers as in version 1 of the paper.

The Lean 4 formalization in `lean/` (with separate `comparator/` harness) proves 8 mapped statements (5 direct, 3 conditional on explicit hypotheses) for Theorem 1.1 and Lemma 3.1 of version 1, checked with Lean 4, `lake comparator`, and `nanoda 0.4.32`, with no custom Lean axioms and no assumed steps of this paper's own proof. The three conditional statements take the cited results of Liu and Salomão (Theorem 1.2 and Proposition 11.2), the symmetric transverse examples and saddle-chart data, the local reversible passage formulas, and the simultaneous geometric realization for the restricted three-body problem as explicit hypotheses; these external results and geometric constructions are not proved here. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statement scope and verification instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lagrange_neck_horseshoes/

## Contents

- `paper/lagrange_neck_horseshoes_v1.pdf`: the paper (v1, 8 pages).
- `paper/lagrange_neck_horseshoes_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `comparator/`: the standalone statement-comparison harness.
- `LICENSE`, `NOTICE`: repository license and copyright notice.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`), Lean 4 formalization (`lean/`), and comparator harness (`comparator/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_lagrange_neck_horseshoes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_lagrange_neck_horseshoes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 06:35:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982118** (`2026-12-29 06:37:17 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_lagrange_neck_horseshoes/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_lagrange_neck_horseshoes/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (91 files under `lean/` and `comparator/`) | RFC 3161 (DigiCert): `2026-12-29 13:06:07 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 13:06 UTC` (pending confirmation)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_lagrange_neck_horseshoes/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_lagrange_neck_horseshoes/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (91 files under `lean/` and `comparator/`) | RFC 3161 (DigiCert): `2026-12-29 14:08:49 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 14:08 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
