# Abelian Lindemann-Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/FRERP.MVHNT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25454591  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25149897  
**Hexagon:** https://hexagonmath.org/2612.01642  
**Companion series:** Paper 3 of 4 on semi-abelian, semi-elliptic, and modular Schanuel theory.  

## Abstract

We prove the Split Semi-Abelian Schanuel Conjecture for every fixed abelian variety A of arbitrary dimension g >= 1 defined over the algebraic numbers, building on the Setting I moving-sheet subgroup-transfer theorem of our companion paper and the December 2026 period-monodromy and Mumford–Tate preprints of OpenAI. Using minimality induction on the split 1-motive together with an exhaustive Zero-Residue and Compact-Albanese dichotomy on a smooth projective model of the subgroup graph closure, we establish full differential rank and the transcendence lower bound dim MT(A) + 2 dim X + r. Two main consequences follow: the full non-CM and CM Split Semi-Abelian and Elliptic Lindemann–Weierstrass Theorem (jointly with all second-kind zeta-values over the full period field, settling Bertolin–Waldschmidt Conjecture 2.3), and the algebraic independence of split semi-abelian logarithms of algebraic points, yielding the Ordinary and Strong Elliptic Four Exponentials Theorems and, for simple abelian varieties, a Strong Abelian Four Exponentials Theorem over the period field.

## Files (`v3`)

- `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3.pdf` — Frozen manuscript PDF (`v3`).
- `abelian_lindemann_weierstrass_semi_abelian_schanuel_v3.tex` — Standalone public LaTeX source (`v3`).
- `lean/`, `comparator/` — Lean 4 formalization companion and independent `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v2/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 8 of 24 checked statements are proved unconditionally (two non-vacuity witnesses for the ambient group and split-motive setup, the ambient-group adjoint and Maurer–Cartan cancellation identities of Section 2.1, Remark 2.1, four-field transcendence-degree additivity of Section 4, and the elliptic-period field lemma and 2 x 2 UFD determinant obstruction of Section 5), and 16 (Proposition 2.2 parts 1–2, Lemma 2.3 parts 1–2, Lemmas 3.1 and 3.2, Theorem 1.1, Corollary 1.2, Lemma 4.1, Theorem 1.3, Corollary 1.4, Theorem 1.5, Corollary 1.6 parts 1–3, and Corollary 1.7) are proved from Deligne's splitting, the companion uniform subgroup-transfer theorem (Goel, 2026), OpenAI's Mumford–Tate and period-orbit bounds (OpenAI, 2026), Wüstholz's subgroup theorem (Wüstholz, 1989), and the paper's unformalized complex-geometric, Weierstrass-shift, and logarithm-independence hypotheses, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional statements of Theorems 1.1, 1.3, and 1.5, Corollaries 1.2, 1.4, 1.6, and 1.7, Proposition 2.2, and Lemmas 2.3, 3.1, 3.2, and 4.1, together with the complex-geometric graph-closure resolution, Albanese construction, and rigidity arguments are not formalized as stated.

## Companion Papers

- Paper 1: *Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with pi* — [Hexagon 2612.01582](https://hexagonmath.org/2612.01582) | [Zenodo DOI 10.5281/zenodo.25142724](https://doi.org/10.5281/zenodo.25142724) | [GitHub](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel)
- Paper 2: *Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves* — [Hexagon 2612.01622](https://hexagonmath.org/2612.01622) | [Zenodo DOI 10.5281/zenodo.25147187](https://doi.org/10.5281/zenodo.25147187) | [GitHub](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic)

## License

- **Manuscript and LaTeX source** (`abelian_lindemann_weierstrass_semi_abelian_schanuel_v3.{pdf,tex}`): Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness** (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:31:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
