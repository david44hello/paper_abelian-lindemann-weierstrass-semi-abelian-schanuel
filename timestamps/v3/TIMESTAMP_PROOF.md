# Cryptographic Timestamp Proof — paper_abelian-lindemann-weierstrass-semi-abelian-schanuel (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_abelian-lindemann-weierstrass-semi-abelian-schanuel (v3)`
- **Proof Package Generated:** `2026-12-23 09:31:34 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c8be645f489d5058da73066800a2b76f2c5c3a86086c660bec015fa631d2e72f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:31:32 UTC** (signed by DigiCert, serial `0x3591FB65AED76E868148378395776CD6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf` | 763,855 | `8369be003de585b505dc15c34c9ef1973f28884dc0a6fe87da73442c4fcb6a97` |
| `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3.tex` | 119,112 | `fe87e3efabd95e2f08aa57cfd2a5a4602bd5efcf76336f159141c2bb22acd52a` |
| `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_source.zip` | 34,629 | `df68906943c40c384977b597ed4a0f53323af0c630109e575275d3ed7e761aef` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c8be645f489d5058da73066800a2b76f2c5c3a86086c660bec015fa631d2e72f`) at **`2026-12-23 09:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf.tsr` certifies `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf` (SHA-256 `8369be003de585b505dc15c34c9ef1973f28884dc0a6fe87da73442c4fcb6a97`) at **`2026-12-23 09:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c8be645f489d5058da73066800a2b76f2c5c3a86086c660bec015fa631d2e72f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf.ots` certifies `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf` (SHA-256 `8369be003de585b505dc15c34c9ef1973f28884dc0a6fe87da73442c4fcb6a97`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454591
- **GitHub:** https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454591`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_abelian-lindemann-weierstrass-semi-abelian-schanuel (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf` and `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
