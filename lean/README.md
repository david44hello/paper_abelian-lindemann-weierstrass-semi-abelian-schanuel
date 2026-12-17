# Lean 4 Formalization — SemiAbelianSchanuel

Lean 4 (`v4.35.0`, `Mathlib v4.35.0`, `module` mode) formalization accompanying:

> Dave Goel, *Abelian Lindemann–Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True* (posted `v1.01`, Zenodo `10.5281/zenodo.25149898`, Hexagon `2612.01642`, base commit `88d09eb79d62c9db8136fb746ec6fbb15dae46d3`).

## Quick Start

From `lean/`:

```bash
./scripts/check.sh
```

This checks `FROZEN_STATEMENTS_SHA256SUMS` (when present), runs the banned-construct scan and claim-map check (`scripts/audit.py --scan`), builds the entire `SemiAbelianSchanuel` library (`lake --no-cache build`), and compares the published `AUDIT.md` against the freshly computed `#print axioms` report without regenerating `AUDIT.md`.

For independent kernel and external checker replay:

```bash
./scripts/kernel_replay.sh
```

## Layout

- `SemiAbelianSchanuel.lean` — Root library aggregator (zero local declarations).
- `SemiAbelianSchanuel/Defs/AmbientGroup.lean` — Pure-Mathlib split ambient group `M_amb = G ⋉ (V ⊕ K^r)`, exact pure-translation adjoint action `pureTransAd`, `RestrictsToPureTransAd`, and `ellipticPeriodMatrix`.
- `SemiAbelianSchanuel/Defs/Inputs.lean` — Explicit source-pinned external and library-boundary interfaces (zero custom kernel axioms anywhere).
- `SemiAbelianSchanuel/Proofs/AmbientAndBase.lean` — Adjoint transfers, Maurer–Cartan cancellation, Remark 2.1 section-change invariance, weight-eigenspace splitting, Proposition 2.2(1)–(2), reduced-field inclusion, simple-abelian multiplicity rank, Weierstrass cubic/shift algebraicity, and non-vacuity witnesses.
- `SemiAbelianSchanuel/Proofs/SchanuelDichotomy.lean` — Explicit integer kernel matrix construction, quotient discrepancy cancellation, Lemma 2.3(1)–(2), `(D^⊥)^⊥ = D`, Lemmas 3.1–3.2, Theorem 1.1 strong induction, Corollary 1.2, and Lemma 4.1 Wüstholz non-torsion deduction.
- `SemiAbelianSchanuel/Proofs/TranscendenceEngine.lean` — Pure-Mathlib transcendence-degree and algebraic-independence engine (four-field additivity, Theorems 1.3 and 1.5, Corollary 1.4, elliptic determinant field lemmas, linear change-of-basis preservation, and Corollary 1.6(1) with periods).
- `SemiAbelianSchanuel/Proofs/UFDFourExp.lean` — Pure-Mathlib unconditional `MvPolynomial` UFD `2 × 2` determinant obstruction and finite-reduction applications for Corollaries 1.6(2), 1.6(3), and 1.7.
- `SemiAbelianSchanuel/Paper/Statements.lean` — All 24 mapped public declarations.
- `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, `PrintAxioms.lean` — Machine-checked audit and documentation.
- `../comparator/` — Standalone `lake comparator` challenge (`Challenge.lean`, `comparator.json`).

## License

All Lean code and scripts in `lean/` and `comparator/` are licensed under the Apache License 2.0 (see `../LICENSE` and `../NOTICE`). The manuscript files at the repository root remain All Rights Reserved.
