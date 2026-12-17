# Abelian Lindemann–Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 13, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25149897](https://doi.org/10.5281/zenodo.25149897) | [Hexagon 2612.01642](https://hexagonmath.org/2612.01642)  
**Companion series:** Paper 3 of 4 on semi-abelian, semi-elliptic, and modular Schanuel theory.  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v2/lean

## Abstract

We prove the Split Semi-Abelian Schanuel Conjecture for every fixed abelian variety A of arbitrary dimension g >= 1 defined over the algebraic numbers, building on the Setting I moving-sheet subgroup-transfer theorem of our companion paper and the December 2026 period-monodromy and Mumford–Tate preprints of OpenAI. Using minimality induction on the split 1-motive together with an exhaustive Zero-Residue and Compact-Albanese dichotomy on a smooth projective model of the subgroup graph closure, we establish full differential rank and the transcendence lower bound dim MT(A) + 2 dim X + r. Two main consequences follow: the full non-CM and CM Split Semi-Abelian and Elliptic Lindemann–Weierstrass Theorem (jointly with all second-kind zeta-values over the full period field, settling Bertolin–Waldschmidt Conjecture 2.3), and the algebraic independence of split semi-abelian logarithms of algebraic points, yielding the Ordinary and Strong Elliptic Four Exponentials Theorems and, for simple abelian varieties, a Strong Abelian Four Exponentials Theorem over the period field. Elementary steps of the proofs are verified in Lean.

## Lean 4 Formalization

The folder [`lean/`](lean/) contains a Lean 4 formalization of elementary steps of the paper's proofs (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope, explicit external hypotheses, and verification instructions.

## Files (`v2`)

- `abelian_lindemann_weierstrass_semi_abelian_schanuel_v2.pdf` — Complete manuscript (`v2`, 21 pages, 3 figures, 1 table; MD5 `41650c08c0bca4723e738a5dca989381`).
- `abelian_lindemann_weierstrass_semi_abelian_schanuel_v2.tex` — Standalone public LaTeX source (`v2`; MD5 `da88afec1cccc00bddf2304ef2888f36`).
- `lean/` — Lean 4 formalization companion (Apache License 2.0).
- `comparator/` — Independent `lake comparator` challenge harness (Apache License 2.0).
- `SHA256SUMS` — SHA-256 manifest for all tracked repository files.

The initial `v1.01` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v1).

## Companion Papers

- Paper 1: *Nesterenko's (2001) Four-of-Five Conjecture Is True, and in Fact Five of Six with pi* — [Hexagon 2612.01582](https://hexagonmath.org/2612.01582) | [Zenodo DOI 10.5281/zenodo.25142724](https://doi.org/10.5281/zenodo.25142724) | [GitHub](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel)
- Paper 2: *Uniform Subgroup Transfer for Periods of Abelian Varieties and Elliptic Curves* — [Hexagon 2612.01622](https://hexagonmath.org/2612.01622) | [Zenodo DOI 10.5281/zenodo.25147187](https://doi.org/10.5281/zenodo.25147187) | [GitHub](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic)

## License

- **Manuscript and LaTeX source** (`abelian_lindemann_weierstrass_semi_abelian_schanuel_v2.{pdf,tex}`): Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness** (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
