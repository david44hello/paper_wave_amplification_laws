# Cryptographic Timestamp Proof — paper_wave_amplification_laws (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_wave_amplification_laws (v1)`
- **Proof Package Generated:** `2026-12-25 11:55:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cc5306f21ec10293c6aaa3d4d6686a92a56b6758b7ba29eab643b72d51599536`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 11:55:22 UTC** (signed by DigiCert, serial `0xBCBD29860DFA2BDF9722568CAE9FDEE6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 11:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `wave_amplification_laws_v1.pdf` | 828,761 | `2dabcaf28b7e1f0e4375bb3b47a87e43e9979b405efd9ecb6e4e0c74fd48aaab` |
| `wave_amplification_laws_v1.tex` | 154,966 | `3f33dd401c25119b96e20f15f56aa6678e8608dfac147e746c66a83390ec41ca` |
| `wave_amplification_laws_v1_source.zip` | 146,414 | `ce1829ea59c93addaa0d5b06035247d15fc917df7cd769309d33c7019b3848a3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cc5306f21ec10293c6aaa3d4d6686a92a56b6758b7ba29eab643b72d51599536`) at **`2026-12-25 11:55:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `wave_amplification_laws_v1.pdf.tsr` certifies `wave_amplification_laws_v1.pdf` (SHA-256 `2dabcaf28b7e1f0e4375bb3b47a87e43e9979b405efd9ecb6e4e0c74fd48aaab`) at **`2026-12-25 11:55:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cc5306f21ec10293c6aaa3d4d6686a92a56b6758b7ba29eab643b72d51599536`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `wave_amplification_laws_v1.pdf.ots` certifies `wave_amplification_laws_v1.pdf` (SHA-256 `2dabcaf28b7e1f0e4375bb3b47a87e43e9979b405efd9ecb6e4e0c74fd48aaab`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25628107
- **GitHub:** https://github.com/david44hello/paper_wave_amplification_laws/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25628107`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_wave_amplification_laws/tree/v1`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_wave_amplification_laws`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_wave_amplification_laws (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `wave_amplification_laws_v1.pdf` and `wave_amplification_laws_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
