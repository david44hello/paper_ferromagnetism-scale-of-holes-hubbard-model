# Cryptographic Timestamp Proof — paper_ferromagnetism-scale-of-holes-hubbard-model (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_ferromagnetism-scale-of-holes-hubbard-model (v2)`
- **Proof Package Generated:** `2026-12-26 15:06:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7547ebca280472bedddd070f417897e753487093fc3120b3636d43b72e9c24ae`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 15:06:10 UTC** (signed by DigiCert, serial `0x1A57852A433866BA1709F11AA87DDFBB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 15:06 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf` | 418,376 | `378a8b4d610bce59d4d7449c95a1ad64e0ca602c10bf32c954dc0015b3913114` |
| `ferromagnetism_scale_of_holes_hubbard_model_v2.tex` | 45,092 | `ee9964096247966acd1bacd064e290ebed43dd8b148f3619ea010abd1a4ef055` |
| `ferromagnetism_scale_of_holes_hubbard_model_v2_source.zip` | 15,660 | `e5cd229630de179716bd4fce14fcf729e4087d16d87670ece9ac7bb34d1d17cc` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7547ebca280472bedddd070f417897e753487093fc3120b3636d43b72e9c24ae`) at **`2026-12-26 15:06:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf.tsr` certifies `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf` (SHA-256 `378a8b4d610bce59d4d7449c95a1ad64e0ca602c10bf32c954dc0015b3913114`) at **`2026-12-26 15:06:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7547ebca280472bedddd070f417897e753487093fc3120b3636d43b72e9c24ae`) — **Pending Bitcoin confirmation — submitted 2026-12-26 15:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf.ots` certifies `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf` (SHA-256 `378a8b4d610bce59d4d7449c95a1ad64e0ca602c10bf32c954dc0015b3913114`) — **Pending Bitcoin confirmation — submitted 2026-12-26 15:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25659628
- **GitHub:** https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25659628`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno -3] Temporary failure in name resolution>))
- **Wayback Machine** (`https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno -3] Temporary failure in name resolution>))
- **Software Heritage** (`https://github.com/david44hello/paper_ferromagnetism-scale-of-holes-hubbard-model`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_ferromagnetism-scale-of-holes-hubbard-model (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf` and `ferromagnetism_scale_of_holes_hubbard_model_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
