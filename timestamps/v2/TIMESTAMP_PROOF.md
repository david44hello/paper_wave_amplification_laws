# Cryptographic Timestamp Proof — paper_wave_amplification_laws (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_wave_amplification_laws (v2)`
- **Proof Package Generated:** `2026-12-26 08:55:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fc3bf1390bb8b841361f87cbd8e2a5f605bf56158e3c52ebecf37009b4f073cf`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 08:55:25 UTC** (signed by DigiCert, serial `0x4AA4644151D044F45F09EDAA507D4634`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 08:55 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `wave_amplification_laws_v2.pdf` | 829,349 | `dad46e62f8e3bc3d2914e65dcd77945c450d3a437674e7767f123cafb8b582cf` |
| `wave_amplification_laws_v2.tex` | 155,263 | `6437bdd6f4103089600760816e35fe607123a71924803b8307ec2af279aca7e2` |
| `wave_amplification_laws_v2_source.zip` | 146,460 | `2a25ec457b35e489b5f7d70bd2d3725212dfe4d02dc34c47131b0f5132b3810a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fc3bf1390bb8b841361f87cbd8e2a5f605bf56158e3c52ebecf37009b4f073cf`) at **`2026-12-26 08:55:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `wave_amplification_laws_v2.pdf.tsr` certifies `wave_amplification_laws_v2.pdf` (SHA-256 `dad46e62f8e3bc3d2914e65dcd77945c450d3a437674e7767f123cafb8b582cf`) at **`2026-12-26 08:55:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fc3bf1390bb8b841361f87cbd8e2a5f605bf56158e3c52ebecf37009b4f073cf`) — **Pending Bitcoin confirmation — submitted 2026-12-26 08:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `wave_amplification_laws_v2.pdf.ots` certifies `wave_amplification_laws_v2.pdf` (SHA-256 `dad46e62f8e3bc3d2914e65dcd77945c450d3a437674e7767f123cafb8b582cf`) — **Pending Bitcoin confirmation — submitted 2026-12-26 08:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643520
- **GitHub:** https://github.com/david44hello/paper_wave_amplification_laws/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643520`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_wave_amplification_laws/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_wave_amplification_laws`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_wave_amplification_laws (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `wave_amplification_laws_v2.pdf` and `wave_amplification_laws_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
