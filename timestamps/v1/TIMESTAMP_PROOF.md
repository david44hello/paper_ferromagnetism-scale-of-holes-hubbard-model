# Cryptographic Timestamp Proof — paper_ferromagnetism-scale-of-holes-hubbard-model (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_ferromagnetism-scale-of-holes-hubbard-model (v1)`
- **Proof Package Generated:** `2026-12-24 03:21:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f47789ddd45529150fed95833ff369d888d3ee2082eab28798a5394ddd9710b1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:21:27 UTC** (signed by DigiCert, serial `0xCEED17E33D6AAD050550F68CB2057D89`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf` | 413,664 | `4fa0d065a8a86747e44247b3c2e1a20519e4566ba200986f0587a2b447fc94c5` |
| `ferromagnetism_scale_of_holes_hubbard_model_v1.tex` | 44,728 | `06da68567c5aa836bcd86ab991250e4223e018357eb7b12bf9f88f84949a1ac2` |
| `ferromagnetism_scale_of_holes_hubbard_model_v1_source.zip` | 15,600 | `4f6647057fcd5ac8188f85e61aeed928b86254d52c3fa92f8f6be313831ee4b9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f47789ddd45529150fed95833ff369d888d3ee2082eab28798a5394ddd9710b1`) at **`2026-12-24 03:21:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf.tsr` certifies `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf` (SHA-256 `4fa0d065a8a86747e44247b3c2e1a20519e4566ba200986f0587a2b447fc94c5`) at **`2026-12-24 03:21:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f47789ddd45529150fed95833ff369d888d3ee2082eab28798a5394ddd9710b1`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf.ots` certifies `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf` (SHA-256 `4fa0d065a8a86747e44247b3c2e1a20519e4566ba200986f0587a2b447fc94c5`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25586833
- **GitHub:** https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25586833`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_ferromagnetism-scale-of-holes-hubbard-model (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf` and `ferromagnetism_scale_of_holes_hubbard_model_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
