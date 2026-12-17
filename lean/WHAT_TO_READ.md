# What to Read — SemiAbelianSchanuel (`107-C/D v1.01`)

Guide for readers inspecting the Lean 4 (`v4.35.0`, `Mathlib v4.35.0`) formalization of:

> Dave Goel, *Abelian Lindemann–Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True*, posted `v1.01` (Zenodo `10.5281/zenodo.25149898`, Hexagon `2612.01642`, TeX MD5 `75b3a279645eab163b93b21ddea1b2ca`, PDF MD5 `1252d01e9b0300b51d4bcfe613372a42`).

## 1. Where to Start

1. **Statements (`SemiAbelianSchanuel/Paper/Statements.lean`)**: Read all 24 mapped public theorems in order (`NV1`–`NV2`, `S21a`–`S21b`, `R21`, `P22a`–`P22b`, `L23a`–`L23b`, `L31`, `L32`, `T11`, `C12`, `L41`, `M_FourField`, `T13`, `C14`, `T15`, `M_EllPi`, `C16a`, `M_UFD4Exp`, `C16b`–`C16c`, `C17`).
2. **Definitions & Explicit External Hypotheses (`SemiAbelianSchanuel/Defs/AmbientGroup.lean`, `Inputs.lean`)**: Every external literature theorem and complex-geometry library boundary is an explicit named Lean structure with **zero custom kernel axioms**.
3. **Machine-Checked Axiom Audit (`AUDIT.md` & `AUDIT_NOTES.md`)**: Lists every mapped declaration, its status (`PROVED` vs `PROVED-GIVEN`), and its exact kernel axioms (`propext`, `Classical.choice`, `Quot.sound` only).

## 2. Unconditional Pure-Mathlib Algebraic Statements & Witnesses (`8` `PROVED` rows)

- **Ambient split group, Maurer–Cartan algebra & witnesses (`NV1`, `NV2`, `S21a`, `S21b`, `R21`):** Full `Group` structure on `M_amb = G ⋉ (V ⊕ K^r)`, exact pure-translation adjoint `pureTransAd` and transfer lemmas for any ambient `AdU` honoring the semidirect shear (`RestrictsToPureTransAd`), Maurer–Cartan constant cancellation, elliptic determinant `det P_E = ω₂ η₁ - ω₁ η₂`, Remark 2.1 section-change invariance, and explicit non-vacuity witnesses (`NV2` witnesses the underlying `FixedAbelianVariety`/`SplitMotiveFamily` interfaces only).
- **Four-Field Transcendence-Degree Additivity (`M_FourField`):** Algebraic additivity on genuine Mathlib `IntermediateField` / `Algebra.trdeg`: four individual upper bounds summing to the join lower bound force exact equality in all four factors and exact relative transcendence degrees.
- **Elliptic Determinant Field Lemma & Linear Change of Basis (`M_EllPi`):** Algebraic field lemma proving independence of `![ω₁, ω₂, ω₂ η₁ - ω₁ η₂]` from `![ω₁, ω₂, η₁, η₂]` (non-CM) and of `![ω₁, ω₂ η₁ - ω₁ η₂]` from `![ω₁, η₁]` + refereed `CMQuasiPeriodData` (CM), plus subfield linear change-of-basis preservation of `AlgebraicIndependent`. (Does not mention `π` directly or derive period-field independence itself.)
- **UFD `2 × 2` Determinant Obstruction (`M_UFD4Exp`):** Unconditional `MvPolynomial` degree-1 irreducibility/primality proof over any field `K ⊆ L` and any `AlgebraicIndependent K v`.

## 3. Conditional Paper Deductions (`16` `PROVED-GIVEN` rows)

- **Proposition 2.2 (`P22a`, `P22b`):** Weight-eigenspace splitting (`U = pr₁(U) × pr₂(U)`) proved in pure Mathlib; fullness `U = ⊤`, `H = M_amb`, and algebraic-endpoint base case proved given refereed `[Del74, §10.1.3–6]`, mixed period-torsor geometry, and `[OAI-MT26, Thm. 1.2]`, `[OAI-Mon26, Thm. 7.3]`, `[Goe26B]`.
- **Lemma 2.3 (`L23a`, `L23b`):** Explicit `(r-1) × r` integer kernel matrix `L`, quotient compatibility cancellation, and rank-nullity contradictions proved in pure Mathlib; given `MinimalityQuotientHyp` (`[Goe26B, Lem. 4.1, Rem. 4.6]` + generic smoothness).
- **Lemmas 3.1–3.2 & Theorem 1.1 (`L31`, `L32`, `T11`):** General zero-residue theorem, raw `dF` inclusion derivation (`derive_D_sub_AdAp`), finite-dimensional `(D^⊥)^⊥ = D`, Case 1/Case 2 elimination, and strong induction on `dim X + r` proved in pure Mathlib; given `SchanuelExternalHyps` (`[Goe26B]` Setting I transfer, `[OAI-MT26]`, `[OAI-Mon26]`, `[Mil08]` + **REFEREED** `[Del74, Del82]` + Hironaka / Albanese geometry).
- **Corollary 1.2 (`C12`):** Derives reduced-field inclusion and simple-`A` multiplicity rank `g * (mPts - finrank D K_ann) = g * finrank D ((Fin mPts → D) ⧸ K_ann)` in pure Mathlib and instantiates `Theorem 1.1`.
- **Lemma 4.1 (`L41`):** Quantifies over all nonzero homomorphisms and `N ≥ 1`, derives `Lie(H_0) = K · (1, N • dφ(z))` via `1 ≤ finrank ≤ 1`, separating refereed `[Wus89, Main Theorem]` from `NoNonconstantP1ToAbelianHyp`.
- **Theorems 1.3 & 1.5, Corollaries 1.4, 1.6(1)–(3), 1.7 (`T13`, `C14`, `T15`, `C16a`–`C16c`, `C17`):** `T13` and `C14` instantiate `Theorem 1.1` (and `C14` instantiates `Lemma 4.1` and derives Weierstrass shift algebraicity from the cubic + `[DLMF 23.10.2]` + section shift), assuming the independent-rank index and field data; `T15` instantiates `Proposition 2.2(2)` at `(A^m, P, α)` and `(0, 0, ∅)`; `C16a` takes basis spanning and period/log independence; `C16b`/`C16c` prove Four Exponentials for the full infinite log spans over `k` and `Qbar` given the corresponding finite independence tests; `C17` proves Strong Abelian Four Exponentials over `Qbar(P_0)` conditional on the finite basis property justified in the paper via point reduction and `Theorem 1.5`.

## 4. Verification Summary

- Verified with Lean `v4.35.0` + Mathlib `v4.35.0`: `./scripts/check.sh` (zero warnings, zero banned constructs, `24/24` standard-only axioms), `./scripts/kernel_replay.sh` (`leanchecker`, `leanchecker --paranoid`, `lean4lean`, `con-leche`, `con-ron`, `nanoda`), `scripts/test_kernel_replay.py`, and `lake comparator` (`comparator/Challenge.lean` vs `SemiAbelianSchanuel`, standard & `--paranoid` with `nanoda`).
