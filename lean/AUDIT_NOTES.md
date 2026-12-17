# Audit Notes — SemiAbelianSchanuel (`107-C/D v1.01`)

This document explains the claim statuses, explicit external/library-boundary hypotheses, and scope boundaries for the machine-generated `AUDIT.md` covering:

> Dave Goel, *Abelian Lindemann–Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True*, posted `v1.01` (TeX MD5 `75b3a279645eab163b93b21ddea1b2ca`, PDF MD5 `1252d01e9b0300b51d4bcfe613372a42`, Git commit `88d09eb79d62c9db8136fb746ec6fbb15dae46d3`).

## 1. Axiom Hygiene

- **Zero `sorry`s, zero `admit`s, zero `native_decide`, zero `unsafe`/`extern`, and zero custom `axiom` declarations** appear anywhere in `SemiAbelianSchanuel`.
- Every one of the **24 mapped declarations** in `SemiAbelianSchanuel.Paper` depends strictly on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), as verified by `scripts/audit.py`, `PrintAxioms.lean`, `scripts/kernel_replay.sh`, and `lake comparator`.
- All outside literature inputs and library-boundary geometric structures enter transparently as explicit named Lean hypotheses in `SemiAbelianSchanuel/Defs/Inputs.lean`.

## 2. Classification of Mapped Rows (`24/24` in `CLAIM_MAP.tsv`)

### A. Unconditional Pure-Mathlib Algebraic Statements and Witnesses (`8` `PROVED` rows)
- **`NV1`** (`nonvacuous_ambient_group_and_elliptic`): explicit witness for `SplitAmbientGroup` and `ellipticPeriodMatrix`.
- **`NV2`** (`nonvacuous_split_motive_setup`): explicit witness for the underlying `FixedAbelianVariety` and `SplitMotiveFamily` interfaces (establishes formal consistency of those structures; does not instantiate geometric abelian varieties in Mathlib).
- **`S21a`** (`ambient_group_ad_and_transfer`): pure-translation adjoint homomorphism `pureTransAd_mul` plus Case 1 toric scaling and Case 2 `G`-invariant abelian transfer for any ambient `AdU` satisfying `RestrictsToPureTransAd` (honoring the semidirect shear on mixed Lie vectors).
- **`S21b`** (`maurer_cartan_cancellation_and_elliptic_det`): exact constant cancellation in the algebraic Maurer–Cartan form `ω = Φ⁻¹ dΦ` and `det P_E = ω₂ η₁ - ω₁ η₂`.
- **`R21`** (`remark_2_1_section_change_preserves_field`): `Qbar`-algebraic section shift preserves `Qbar(P, ℓ)`.
- **`M_FourField`** (`four_field_additivity_pure`): algebraic four-field transcendence-degree additivity and mutual algebraic independence on Mathlib `IntermediateField` / `Algebra.trdeg`.
- **`M_EllPi`** (`elliptic_period_pi_and_linear_cob_pure`): algebraic field lemma on the determinant `ω₂ η₁ - ω₁ η₂` given independent period entries (in the non-CM case `![ω₁, ω₂, η₁, η₂]` and in the CM case `![ω₁, η₁]` together with `CMQuasiPeriodData`, refereed `[Mas75, BW25]`), plus subfield linear change-of-basis preservation of `AlgebraicIndependent`. (Does not mention `π` directly or derive period-field independence itself.)
- **`M_UFD4Exp`** (`ufd_two_by_two_four_exponentials_pure`): unconditional `MvPolynomial` UFD degree-1 primality & `2 × 2` determinant obstruction over any field `K ⊆ L` and any `AlgebraicIndependent K v`.

### B. Conditional Paper Deductions (`16` `PROVED-GIVEN` rows — explicit source-pinned hypotheses)
Each theorem and corollary in Sections 2–5 of `107-C/D v1.01` is formalized relative to the paper's explicit external and geometric inputs, with direct intra-Lean instantiations (`P22a → P22b → T15`, `P22b + L23a/b + L31/L32 → T11 → C12`, `T11 → T13`, `L41 + T11 + WeierstrassShiftData → C14`, `M_EllPi → C16a`, finite-reduction `M_UFD4Exp → C16b, C16c, C17`):

| Hypothesis structure (`Defs/Inputs.lean`) | Source & Refereed Status | Exact Scope |
|---|---|---|
| `DeligneSplittingHyp` | `[Del74, §10.1.3–6]` (**REFEREED**) + Poincaré complete reducibility / Riemann correspondence | Rational splitting of pushforward `1`-motive implies torsion / root-of-unity on proper projected components `pr₁(U)`, `pr₂(U)` (weight splitting `U = pr₁(U) × pr₂(U)` proved in pure Mathlib) |
| `AlgebraicBaseData` mixed torsor upper bound & local embedding | `[Del82, Prop. 2.9, Thm. 2.11, Cor. 6.4]` (**REFEREED** for pure periods) + mixed period-torsor geometry | Upper bound `trdeg ≤ dim M_amb` and local biholomorphism full rank for constant algebraic endpoints |
| `OAIMumfordTateHyp` | `[OAI-MT26, Thm. 1.2]` commit `0a7d702` | Connected `2`-adic Galois image dimension equals `dim MT(M_0)` for finite sums of `1`-motives over a number field |
| `OAIPeriodOrbitHyp` | `[OAI-Mon26, Thm. 7.3]` commit `0a7d702` + `[Goe26B, Lem. 3.1, Prop. 3.3(2), §4.2]` | `trdeg_{Qbar} Qbar(c_{M_0}) ≥ dim G_2(M_0)` for compatibly presented systems at number-field points |
| `MinimalityQuotientHyp` | `[Goe26B, Lem. 4.1, Rem. 4.6]` + generic smoothness | Existence of quotient morphisms `W → W'` matching `π_L` and `π_φ` (explicit integer kernel matrix `L`, quotient compatibility cancellation, and rank-nullity proved in pure Mathlib) |
| `SettingITransferHyp` | `[Goe26B v1.02, Thm. 1.1(2) Setting I]` | Supplies ONLY a valid `(H*, v)` pair via opaque predicate `IsValidTransfer`; neither `D` nor either dichotomy branch |
| `GraphClosureDichotomyData`, `Case1DiskResidueData`, `Case2AlbaneseLoopData` | Hironaka resolution (**REFEREED**), `[Mil08, Thm. 3.2]` (course notes), Albanese / rigidity / `H₁` surjection | Raw differential identity `dF_q = Ad(u)(ω - u⁻¹ du)` on `Γ_an ∩ U_max`, transverse-disk decomposition, and Albanese loop data (`D ⊆ Ad(u) A_p`, zero residue, `(D^⊥)^⊥ = D`, `Ad` scaling, `G`-invariance, and both contradictions proved in pure Mathlib) |
| `WustholzSubgroupHyp` | `[Wus89, Main Theorem]` (**REFEREED**) | Positive-dimensional connected algebraic subgroup `H_0 ⊆ G_a × X'` with `Lie(H_0) ≤ K · (1, w)` (exact equality `Lie(H_0) = K · (1, w)` and quantification over all nonzero `φ`, `N ≥ 1` proved in pure Mathlib) |
| `NoNonconstantP1ToAbelianHyp` | Properness of abelian varieties + vanishing of holomorphic `1`-forms on `P¹` | Rules out a `1`-dimensional algebraic subgroup `H_0 ⊆ G_a × X'` with Lie algebra `K · (1, w)` and `w ≠ 0` |
| `CMQuasiPeriodData` | `[Mas75]`, `[BW25, eq. (3.5)]` (**REFEREED**) | `η₂ = τ̄ η₁ + γ_CM ω₁` for CM elliptic curves |
| `WeierstrassShiftData` | Weierstrass cubic + `[DLMF 23.10.2]` (**reference formula**) + algebraic section difference | Explicit half-period addition + section-change equation (algebraicity of `wp'(p_i)` and `ζ_i + ζ(p_i)` over `Qbar(wp(p_i))` is DERIVED in pure Mathlib via `WeierstrassShiftData.shift_algebraic_proved`) |

## 3. Scope Notes & Non-Counted Items

- **Library boundary:** Mathlib `v4.35.0` has transcendence bases, finite transcendence degree (`Algebra.trdeg`, `FinTrdeg`), `MvPolynomial` unique factorization, and basic elliptic curves, but lacks universal vector extensions `X^♮`, mixed Hodge / `2`-adic comparison realizations, Mumford–Tate groups of `1`-motives, Hironaka resolution, and Albanese varieties. Accordingly, geometric objects enter through explicit source-pinned abstract interfaces; the paper's algebraic, linear-algebraic, inductive, transcendence-degree, and UFD deductions are proved in full inside Lean 4.
- **Specific row scope notes:**
  - `T13` and `C14` instantiate `Theorem 1.1` (and `C14` instantiates `Lemma 4.1`) assuming the independent-rank index `i` and field data (`F_P0`, `F_P`, `F_zeta`, `F_exp` / Weierstrass values). `T13` proves exact four-field equality, relative transcendence degree `2 dim X + r` over `Qbar(P_0)`, and algebraic independence of supplied values in `F_P` over `Qbar(P_0, ζ, e^u)` given their algebraic independence over `Qbar`.
  - `C16a` takes the basis spanning hypotheses, period-entry independence (non-CM or CM with `CMQuasiPeriodData`), and `AlgebraicIndependent F_PE (Sum.elim v' u')`.
  - `C16b` and `C16c` prove Four Exponentials for the full infinite log spans `LogE` (over `k`) and `insert 1 (LogE ∪ LogGm)` (over `Qbar`) given the corresponding finite independence tests supplied by `C16a`.
  - `C17` proves Strong Abelian Four Exponentials over `K_P = Qbar(P_0)` for the full infinite span of `1`, `LogA`, `LogGm`, conditional on the finite basis property `hLog_fin_basis` (justified in the paper via point reduction modulo torsion and `Theorem 1.5`).
- **Not counted:** Section 6 Open Questions (`Open Question 6.1`, `Open Question 6.2`), narrative introduction/discussion remarks, and the Gao–Ullmo counterexample citation are open questions / discussion context (`NOT COUNTED`).
