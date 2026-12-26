# Light Doping Makes the Strongly Repulsive Hubbard Model Ferromagnetic on the Scale of the Holes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/PZGJZ.CTNMR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25659628  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25586832

## Abstract

Nagaoka's theorem says that one hole in the half-filled Hubbard model at infinite repulsion makes all spins parallel. We show that a low positive density δ of holes makes the spins parallel on the scale of the holes, if the repulsion U is infinite or large enough depending on δ. We consider ground states on the square and the simple cubic lattice (d = 2 and d = 3) with nearest neighbor hops, in the thermodynamic limit. If U δ^((d+2)/d) is at least a constant that is given by the energy density of the Heisenberg antiferromagnet, in particular at infinite repulsion, then the average of ⟨S_x·S_(x+y)⟩ over the translations tends to its largest value 1/4 as δ → 0, uniformly for all nonzero distances |y| up to any fixed multiple of the mean distance δ^(-1/d) of the holes. On this scale the holes are a free Fermi sea. If U δ^((d+2)/d) is fixed below this constant, then a box whose side is a fixed multiple of the distance of the holes is, with an explicit probability, one ferromagnet with a free Fermi sea of holes, and otherwise it contains no hole. This is the phase separation proposed by Emery, Kivelson and Lin, seen on the scale of the holes. This excludes, up to a vanishing fraction of the holes, polarons, droplets with a bounded number of holes, and stripes whose width is a bounded multiple of the distance of the holes. It does not exclude structures on larger scales. We do not show long range order, and we do not show that the hole-rich part is connected. The proof uses a term that was dropped in earlier work: in a sharp inequality of the type of Berezin, Li and Yau for particles in a turning spin background, the excess of the energy controls the turning of the background, the boundary of the magnetic region, and the distance of the one-particle density matrix from the Fermi projection.

## Lean 4 Verification

Lean 4 and nanoda 0.4.32 checked the proofs of Theorems 1.1 and 1.2. The five statements compared by lake comparator use only Lean’s three standard axioms. No outside results are assumed.

The proof covers spin correlations on the scale of the hole spacing and the limiting distribution of empty sites and spin estimates in a random window. At infinite repulsion the results concern exact projected ground states. The physical interpretations concerning polarons, droplets and stripes are outside the formalization. See [the statements and their scope](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/tree/main/lean

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ferromagnetism-scale-of-holes-hubbard-model/

## Contents

- `paper/ferromagnetism_scale_of_holes_hubbard_model_v2.pdf`: the paper (v2, 10 pages).
- `paper/ferromagnetism_scale_of_holes_hubbard_model_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.00`** — [`timestamps/v1.00/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/blob/main/timestamps/v1.00/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.00/SHA256SUMS.txt`](https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/blob/main/timestamps/v1.00/SHA256SUMS.txt) (733 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 08:52:19 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 08:52 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:21:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 15:06:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981698** (`2026-12-26 15:32:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
