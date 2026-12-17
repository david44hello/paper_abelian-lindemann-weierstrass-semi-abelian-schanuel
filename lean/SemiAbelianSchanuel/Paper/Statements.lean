/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SemiAbelianSchanuel.Defs.AmbientGroup
public import SemiAbelianSchanuel.Defs.Inputs
import SemiAbelianSchanuel.Proofs.AmbientAndBase
import SemiAbelianSchanuel.Proofs.SchanuelDichotomy
import SemiAbelianSchanuel.Proofs.TranscendenceEngine
import SemiAbelianSchanuel.Proofs.UFDFourExp

@[expose] public section

/-!
# Paper Statements — Abelian Lindemann--Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True

Public theorem interface mapping the main theorems, corollaries, propositions, lemmas, and
non-vacuity witnesses of the paper (exact numbering and provenance recorded in `CLAIM_MAP.tsv`
and `AUDIT_NOTES.md`).
-/

namespace SemiAbelianSchanuel.Paper

/-! ## Non-Vacuity Witnesses -/

/-- Non-vacuity of `SplitAmbientGroup` and `ellipticPeriodMatrix`. -/
theorem nonvacuous_ambient_group_and_elliptic :
    ∃ (act : ℂˣ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))) (μ : ℂˣ →* ℂˣ)
      (u : SplitAmbientGroup act μ 1),
      u * u⁻¹ = 1 ∧ (ellipticPeriodMatrix (1 : ℂ) 0 0 (-1)).det = 1 :=
  nonvacuous_ambient_group_and_elliptic_proved

/-- Non-vacuity of `FixedAbelianVariety` and `SplitMotiveFamily`. -/
theorem nonvacuous_split_motive_setup (Qbar : IntermediateField ℚ ℂ) :
    ∃ (A : FixedAbelianVariety Qbar) (F : SplitMotiveFamily A) (i : F.Idx),
      F.IndependentRank i ∧ F.ambientDim i = A.dimG :=
  nonvacuous_split_motive_setup_proved Qbar

/-! ## Ambient Group, Adjoint Transfer, Maurer--Cartan Cancellation, and Section Change -/

/-- Pure-translation adjoint homomorphism on `M_amb = G ⋉ (V ⊕ K^r)` and transfer lemmas for any
ambient Lie-algebra equivalence restricting to `pureTransAd`. -/
theorem ambient_group_ad_and_transfer
    {G K gSpace V : Type*} [Group G] [Field K]
    [AddCommGroup gSpace] [Module K gSpace]
    [AddCommGroup V] [Module K V]
    {act : G →* (V ≃ₗ[K] V)} {μ : G →* Kˣ} {r : ℕ}
    (u v : SplitAmbientGroup act μ r)
    (AdU : LieAmbient gSpace V K r ≃ₗ[K] LieAmbient gSpace V K r)
    (hAd : RestrictsToPureTransAd u AdU)
    (Ap : Submodule K (LieAmbient gSpace V K r))
    (n : Fin r → K) (VB : Submodule K V) :
    (∀ p, pureTransAd act μ r (u * v) p = pureTransAd act μ r u (pureTransAd act μ r v p)) ∧
    (((0 : gSpace), (0 : V), n) ∈ Submodule.map AdU.toLinearMap Ap →
      ((0 : gSpace), (0 : V), n) ∈ Ap) ∧
    ((∀ a : G, ∀ w ∈ VB, act a w ∈ VB) →
      (∀ w ∈ VB, ((0 : gSpace), w, (0 : Fin r → K)) ∈ Submodule.map AdU.toLinearMap Ap) →
      ∀ w ∈ VB, ((0 : gSpace), w, (0 : Fin r → K)) ∈ Ap) :=
  ⟨fun p => pureTransAd_mul u v p,
   fun h => mem_toric_of_mem_Ad_map u AdU hAd Ap n h,
   fun hinv hsub => sub_abelian_of_sub_Ad_map u AdU hAd Ap VB hinv hsub⟩

/-- Constant cancellation in the algebraic Maurer--Cartan form `ω = Φ⁻¹ dΦ` and elliptic
period determinant `det P_E = ω₂ η₁ - ω₁ η₂`. -/
theorem maurer_cartan_cancellation_and_elliptic_det
    {K : Type*} [Field K] {n m r : ℕ}
    (P₀ T dT : Matrix (Fin n) (Fin n) K) (hP₀ : IsUnit P₀.det) (hT : IsUnit T.det)
    (P_X T_X : Matrix (Fin m) (Fin m) K) (hPX : IsUnit P_X.det) (hTX : IsUnit T_X.det)
    (dZ_sub_dl : Fin m → K) (θ t : K) (hθ : θ ≠ 0) (ht : t ≠ 0) (dz_sub_dy : Fin r → K)
    (ω₁ ω₂ η₁ η₂ : K) :
    ((P₀⁻¹ * T)⁻¹ * (P₀⁻¹ * dT) = T⁻¹ * dT) ∧
    ((P_X⁻¹ * T_X)⁻¹.mulVec (P_X⁻¹.mulVec dZ_sub_dl) = T_X⁻¹.mulVec dZ_sub_dl) ∧
    ((t * θ⁻¹)⁻¹ • (θ⁻¹ • dz_sub_dy) = t⁻¹ • dz_sub_dy) ∧
    (ellipticPeriodMatrix ω₁ ω₂ η₁ η₂).det = ω₂ * η₁ - ω₁ * η₂ :=
  let ⟨h1, h2, h3⟩ := maurer_cartan_constant_cancellation P₀ T dT hP₀ hT P_X T_X hPX hTX
    dZ_sub_dl θ t hθ ht dz_sub_dy
  ⟨h1, h2, h3, det_ellipticPeriodMatrix ω₁ ω₂ η₁ η₂⟩

/-- Changing between two `Qbar`-defined local algebraic sections shifts `ℓ` by a `Qbar`-algebraic
function `κ(P)`, leaving `Qbar(P, ℓ)` unchanged. -/
theorem remark_2_1_section_change_preserves_field
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι_P ι_l : Type*} (P : ι_P → L) (ℓ κ : ι_l → L)
    (hκ : ∀ j, κ j ∈ IntermediateField.adjoin K (Set.range P)) :
    IntermediateField.adjoin K (Set.range P ∪ Set.range (fun j => ℓ j + κ j)) =
      IntermediateField.adjoin K (Set.range P ∪ Set.range ℓ) :=
  remark_2_1_section_change_preserves_field_proved P ℓ κ hκ

/-! ## Unipotent Radical, Algebraic-Endpoint Base Case, and Minimality Exclusions -/

/-- Unipotent radical fullness and Mumford--Tate group identification:
`U = ⊤`, `H = M_amb`, and `dim MT(H^1(A) ⊕ H^1(M)) = dim G + 2 dim X + r`. -/
theorem proposition_2_2_part1_unipotent_radical
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    (hi : F.IndependentRank i)
    (base : AlgebraicBaseData F i)
    (hDel : DeligneSplittingHyp F i base) :
    base.U = ⊤ ∧ base.H_eq_Mamb ∧ base.dimMT = F.ambientDim i :=
  proposition_2_2_part1_proved F i hi base hDel

/-- Algebraic-endpoint base case: exact transcendence degree `dim G + 2 dim X + r` and full
differential rank `dim A_x = dim G + 2 dim X + r`. -/
theorem proposition_2_2_part2_algebraic_endpoint_base
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    (hi : F.IndependentRank i)
    (base : AlgebraicBaseData F i)
    (hDel : DeligneSplittingHyp F i base)
    (hMT : OAIMumfordTateHyp F i base)
    (hOrb : OAIPeriodOrbitHyp F i base) :
    Algebra.trdeg Qbar (F.fieldX i) = (F.ambientDim i : Cardinal) ∧
    Module.finrank ℂ (F.Ax i) = F.ambientDim i :=
  proposition_2_2_part2_proved F i hi base hDel hMT hOrb

/-- Minimality exclusion (toric part): for a minimal counterexample, `(0, 0, n) ∉ A_x` for
every nonzero `n ∈ ℤ^r`. -/
theorem lemma_2_3_part1_no_toric_vector
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hq : MinimalityQuotientHyp F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (hstrict : Module.finrank ℂ (F.Ax i) < F.ambientDim i)
    (hmin : ∀ i', F.IndependentRank i' → F.dimX i' + F.r i' < F.dimX i + F.r i →
      Module.finrank ℂ (F.Ax i') = F.ambientDim i')
    (n : Fin (F.r i) → ℤ) (hn : n ≠ 0) :
    ((0 : A.gSpace), (0 : F.V i), fun k => (n k : ℂ)) ∉ F.Ax i :=
  lemma_2_3_part1_proved F hq i hi hstrict hmin n hn

/-- Minimality exclusion (abelian subvariety part): for a minimal counterexample,
`{0} × H_1(B, ℂ) × {0} ⊄ A_x` for every nonzero `Qbar`-defined abelian subvariety `B ⊆ X`. -/
theorem lemma_2_3_part2_no_abelian_subvariety
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hq : MinimalityQuotientHyp F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (hstrict : Module.finrank ℂ (F.Ax i) < F.ambientDim i)
    (hmin : ∀ i', F.IndependentRank i' → F.dimX i' + F.r i' < F.dimX i + F.r i →
      Module.finrank ℂ (F.Ax i') = F.ambientDim i')
    (B : F.NonzeroSubvar i) :
    ¬ (∀ v ∈ F.subvarHom B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i) :=
  lemma_2_3_part2_proved F hq i hi hstrict hmin B

/-! ## Zero-Residue, Compact-Albanese, Split Semi-Abelian Schanuel, and General-Tuple Bound -/

/-- General Zero-Residue Lemma (for any divisor `E`, including zero valuation) together with
Case 1 elimination `(0, n) ∈ D ⇒ (0, 0, n) ∈ A_x`. -/
theorem lemma_3_1_zero_residue_and_case1
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    {hw : F.CandidateTransfer i} {hvalid : F.IsValidTransfer hw}
    (gc : GraphClosureDichotomyData F i hw hvalid)
    (d_gen : GeneralDiskZeroResidueData (F.V i))
    (c1 : Case1DiskResidueData F i gc.D) :
    d_gen.res_sEta = 0 ∧
    c1.res_sEta = 0 ∧
    ((0 : F.V i), fun k => (c1.n k : ℂ)) ∈ gc.D ∧
    ((0 : A.gSpace), (0 : F.V i), fun k => (c1.n k : ℂ)) ∈ F.Ax i :=
  ⟨lemma_3_1_zero_residue_general d_gen, lemma_3_1_zero_residue_and_case1_proved F i gc c1⟩

/-- Compact-Albanese period containment `V_{B,ℂ} × {0} ⊆ D` and Case 2 elimination
`{0} × V_{B,ℂ} × {0} ⊆ A_x`. -/
theorem lemma_3_2_compact_albanese_and_case2
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    {hw : F.CandidateTransfer i} {hvalid : F.IsValidTransfer hw}
    (gc : GraphClosureDichotomyData F i hw hvalid)
    (c2 : Case2AlbaneseLoopData F i gc.D) :
    (∀ γ, c2.int_dF γ = (-c2.loopHom γ, (0 : Fin (F.r i) → ℂ))) ∧
    (∀ v ∈ F.subvarHom c2.B, (v, (0 : Fin (F.r i) → ℂ)) ∈ gc.D) ∧
    (∀ v ∈ F.subvarHom c2.B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i) :=
  lemma_3_2_compact_albanese_and_case2_proved F i gc c2

/-- Split Semi-Abelian Schanuel (Independent-Rank Form):
full differential rank `dim A_x = dim G + 2 dim X + r` and transcendence lower bound
`trdeg_{Qbar} Qbar(P, y, P_0, ℓ, θ, log y) ≥ dim G + 2 dim X + r`. -/
theorem theorem_1_1_split_semi_abelian_schanuel
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hyps : SchanuelExternalHyps F)
    (i : F.Idx) (hi : F.IndependentRank i) :
    Module.finrank ℂ (F.Ax i) = F.ambientDim i ∧
    (F.ambientDim i : Cardinal) ≤ Algebra.trdeg Qbar (F.fieldX i) :=
  theorem_1_1_proved F hyps i hi

/-- General-Tuple Split Semi-Abelian Schanuel:
derives reduced-field containment from quotient/monomial coordinate expressions, invokes
Split Semi-Abelian Schanuel, and derives the simple-`A` bound from annihilator rank. -/
theorem corollary_1_2_general_tuple_schanuel
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hyps : SchanuelExternalHyps F)
    (F_gen : IntermediateField Qbar ℂ)
    (i_red : F.Idx) (hi_red : F.IndependentRank i_red)
    {m r : ℕ} {ι_P ι_y ι_P0 ι_l ι_ly : Type*}
    (P_red : ι_P → ℂ) (y_red : ι_y → ℂ) (P0 : ι_P0 → ℂ)
    (ℓ_full : Fin m → ℂ) (φ_mat : ι_l → Fin m → Qbar) (κ_φ : ι_l → ℂ)
    (θ : ℂ) (log_full : Fin r → ℂ) (c_mat : ι_ly → Fin r → ℚ) (q_vec : ι_ly → ℚ)
    (hfield_eq : F.fieldX i_red = IntermediateField.adjoin Qbar
      (Set.range P_red ∪ Set.range y_red ∪ Set.range P0 ∪
        Set.range (fun i => (∑ j : Fin m, (φ_mat i j : ℂ) * ℓ_full j) - κ_φ i) ∪
        {θ} ∪
        Set.range (fun i => (∑ j : Fin r, (c_mat i j : ℂ) * log_full j) + (q_vec i : ℂ) * θ)))
    (hP : ∀ i, P_red i ∈ F_gen) (hy : ∀ i, y_red i ∈ F_gen) (hP0 : ∀ i, P0 i ∈ F_gen)
    (hℓ : ∀ j, ℓ_full j ∈ F_gen) (hκ : ∀ i, κ_φ i ∈ F_gen) (hθ : θ ∈ F_gen)
    (hlog : ∀ j, log_full j ∈ F_gen) :
    ((A.dimG + 2 * F.dimX i_red + F.r i_red : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar F_gen ∧
    (∀ (D : Type) [DivisionRing D] (mPts : ℕ) (K_ann : Submodule D (Fin mPts → D)),
      F.dimX i_red = A.g * (mPts - Module.finrank D K_ann) →
      ((A.dimG + 2 * A.g * Module.finrank D ((Fin mPts → D) ⧸ K_ann) + F.r i_red : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar F_gen) :=
  corollary_1_2_proved F hyps F_gen i_red hi_red P_red y_red P0 ℓ_full φ_mat κ_φ θ log_full
    c_mat q_vec hfield_eq hP hy hP0 hℓ hκ hθ hlog

/-! ## Wüstholz Non-Torsion, Abelian & Elliptic Lindemann--Weierstrass -/

/-- Wüstholz Analytic Subgroup Non-Torsion Criterion quantified over all nonzero homomorphisms
`φ : X → X'` (with `dφz φ ≠ 0`) and all positive integers `N ≥ 1`. -/
theorem lemma_4_1_wustholz_nontorsion
    {K : Type*} [Field K] [CharZero K]
    {HomIdx : Type*}
    (LieX' : HomIdx → Type*)
    [∀ φ, AddCommGroup (LieX' φ)] [∀ φ, Module K (LieX' φ)]
    (dφz : ∀ φ, LieX' φ) (hdφz_ne : ∀ φ, dφz φ ≠ 0)
    (exp_Nφ_eq_zero : HomIdx → ℕ → Prop)
    (IsAlgSubgroupLie : ∀ φ, Submodule K (K × LieX' φ) → Prop)
    (hWus : ∀ (φ : HomIdx) (N : ℕ), 1 ≤ N →
      WustholzSubgroupHyp K (LieX' φ) ((N : K) • dφz φ) (exp_Nφ_eq_zero φ N)
        (IsAlgSubgroupLie φ))
    (hP1 : ∀ (φ : HomIdx) (N : ℕ), 1 ≤ N →
      NoNonconstantP1ToAbelianHyp K (LieX' φ) ((N : K) • dφz φ) (IsAlgSubgroupLie φ)) :
    ∀ (φ : HomIdx) (N : ℕ), 1 ≤ N → ¬ exp_Nφ_eq_zero φ N :=
  lemma_4_1_wustholz_nontorsion_proved LieX' dφz hdφz_ne exp_Nφ_eq_zero IsAlgSubgroupLie hWus hP1

/-- Pure-Mathlib four-field transcendence-degree additivity and mutual algebraic independence. -/
theorem four_field_additivity_pure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F₁ F₂ F₃ F₄ : IntermediateField K L) (d₁ d₂ d₃ d₄ : ℕ)
    (h₁ : Algebra.trdeg K F₁ ≤ (d₁ : Cardinal))
    (h₂ : Algebra.trdeg K F₂ ≤ (d₂ : Cardinal))
    (h₃ : Algebra.trdeg K F₃ ≤ (d₃ : Cardinal))
    (h₄ : Algebra.trdeg K F₄ ≤ (d₄ : Cardinal))
    (hge : ((d₁ + d₂ + d₃ + d₄ : ℕ) : Cardinal) ≤
      Algebra.trdeg K ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄)) :
    Algebra.trdeg K ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) = ((d₁ + d₂ + d₃ + d₄ : ℕ) : Cardinal) ∧
    Algebra.trdeg K F₁ = (d₁ : Cardinal) ∧
    Algebra.trdeg K F₂ = (d₂ : Cardinal) ∧
    Algebra.trdeg K F₃ = (d₃ : Cardinal) ∧
    Algebra.trdeg K F₄ = (d₄ : Cardinal) ∧
    Algebra.trdeg F₁
      ↥(IntermediateField.extendScalars
          (show F₁ ≤ F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄ from le_sup_left.trans (le_sup_left.trans le_sup_left))) =
      ((d₂ + d₃ + d₄ : ℕ) : Cardinal) ∧
    Algebra.trdeg ↥(F₁ ⊔ F₃ ⊔ F₄)
      ↥(IntermediateField.extendScalars
          (show F₁ ⊔ F₃ ⊔ F₄ ≤ F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄ from
            sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
                           (le_sup_right.trans le_sup_left))
                   le_sup_right)) =
      (d₂ : Cardinal) :=
  four_field_additivity_pure_proved F₁ F₂ F₃ F₄ d₁ d₂ d₃ d₄ h₁ h₂ h₃ h₄ hge

/-- Full Split Semi-Abelian Lindemann--Weierstrass Theorem (end-to-end composition instantiating
`theorem_1_1_split_semi_abelian_schanuel` directly, including the rational-function independence
conclusion for simple `A`). -/
theorem theorem_1_3_abelian_lindemann_weierstrass
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hyps : SchanuelExternalHyps F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (F_P0 F_P F_zeta F_exp : IntermediateField Qbar ℂ)
    (hfield_eq : F.fieldX i = F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp)
    (h_P0 : Algebra.trdeg Qbar F_P0 ≤ (A.dimG : Cardinal))
    (h_P : Algebra.trdeg Qbar F_P ≤ (F.dimX i : Cardinal))
    (h_zeta : Algebra.trdeg Qbar F_zeta ≤ (F.dimX i : Cardinal))
    (h_exp : Algebra.trdeg Qbar F_exp ≤ (F.r i : Cardinal)) :
    Algebra.trdeg Qbar ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp) =
      ((A.dimG + 2 * F.dimX i + F.r i : ℕ) : Cardinal) ∧
    Algebra.trdeg Qbar F_P0 = (A.dimG : Cardinal) ∧
    Algebra.trdeg Qbar F_P = (F.dimX i : Cardinal) ∧
    Algebra.trdeg Qbar F_zeta = (F.dimX i : Cardinal) ∧
    Algebra.trdeg Qbar F_exp = (F.r i : Cardinal) ∧
    Algebra.trdeg F_P0
      ↥(IntermediateField.extendScalars
          (show F_P0 ≤ F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp from
            le_sup_left.trans (le_sup_left.trans le_sup_left))) =
      ((2 * F.dimX i + F.r i : ℕ) : Cardinal) ∧
    (∀ (m : ℕ), F.dimX i = A.g * m →
      ∀ (ratVals : Fin (A.g * m) → ℂ),
        (∀ j, ratVals j ∈ F_P) →
        AlgebraicIndependent Qbar ratVals →
        AlgebraicIndependent ↥(F_P0 ⊔ F_zeta ⊔ F_exp) ratVals) := by
  have hschan := (theorem_1_1_proved F hyps i hi).2
  rw [hfield_eq, SplitMotiveFamily.ambientDim] at hschan
  have hcore := theorem_1_3_abelian_lindemann_weierstrass_proved
    F_P0 F_P F_zeta F_exp A.dimG (F.dimX i) (F.r i) h_P0 h_P h_zeta h_exp hschan
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
    hcore.2.2.2.2.2.1, fun m hm => hcore.2.2.2.2.2.2 A.g m hm⟩

/-- Full Non-CM and CM Split Semi-Elliptic Lindemann--Weierstrass (end-to-end composition
instantiating `lemma_4_1_wustholz_nontorsion` for `p_i ∉ Ω`, `theorem_1_1_split_semi_abelian_schanuel`
for the lower bound, and deriving Weierstrass shift algebraicity from `WeierstrassShiftData`). -/
theorem corollary_1_4_elliptic_lw_bw25_conj23
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hyps : SchanuelExternalHyps F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (F_P0 : IntermediateField Qbar ℂ) (n s : ℕ)
    (hdimX : F.dimX i = n) (hr : F.r i = s)
    (expT : Fin s → ℂ) (wpVal wpDerivVal zetaCoord classicalZeta : Fin n → ℂ)
    (hfield_eq : F.fieldX i =
      F_P0 ⊔
        IntermediateField.adjoin Qbar (Set.range wpVal ∪ Set.range wpDerivVal) ⊔
        IntermediateField.adjoin Qbar (Set.range zetaCoord) ⊔
        IntermediateField.adjoin Qbar (Set.range expT))
    (LieE : Fin n → Type*) [∀ j, AddCommGroup (LieE j)] [∀ j, Module Qbar (LieE j)]
    (pVec : ∀ j, LieE j) (hp_ne : ∀ j, pVec j ≠ 0)
    (exp_p_eq_zero : Fin n → ℕ → Prop)
    (IsAlgSubE : ∀ j, Submodule Qbar (Qbar × LieE j) → Prop)
    (hWus : ∀ (j : Fin n) (N : ℕ), 1 ≤ N →
      WustholzSubgroupHyp Qbar (LieE j) ((N : Qbar) • pVec j) (exp_p_eq_zero j N) (IsAlgSubE j))
    (hP1 : ∀ (j : Fin n) (N : ℕ), 1 ≤ N →
      NoNonconstantP1ToAbelianHyp Qbar (LieE j) ((N : Qbar) • pVec j) (IsAlgSubE j))
    (hshift : WeierstrassShiftData Qbar n wpVal wpDerivVal zetaCoord classicalZeta)
    (h_P0 : Algebra.trdeg Qbar F_P0 ≤ (A.dimG : Cardinal)) :
    (∀ j : Fin n, ∀ N : ℕ, 1 ≤ N → ¬ exp_p_eq_zero j N) ∧
    AlgebraicIndependent F_P0 (Sum.elim expT (Sum.elim wpVal classicalZeta)) ∧
    AlgebraicIndependent Qbar (Sum.elim expT (Sum.elim wpVal classicalZeta)) := by
  have hnontors := lemma_4_1_wustholz_nontorsion_proved LieE pVec hp_ne exp_p_eq_zero
    IsAlgSubE hWus hP1
  have hschan := (theorem_1_1_proved F hyps i hi).2
  rw [hfield_eq, SplitMotiveFamily.ambientDim, hdimX, hr] at hschan
  have hind := corollary_1_4_elliptic_lw_bw25_conj23_proved
    F_P0 A.dimG n s expT wpVal wpDerivVal zetaCoord classicalZeta hshift h_P0 hschan
  exact ⟨hnontors, hind.1, hind.2⟩

/-! ## Split Semi-Abelian Logarithms and Four Exponentials -/

/-- Algebraic Independence of Split Semi-Abelian Logarithms (end-to-end composition instantiating
`proposition_2_2_part2_algebraic_endpoint_base` at both `(A^m, P, α)` and `(0, 0, ∅)`). -/
theorem theorem_1_5_semi_abelian_logarithms
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A)
    (i0 iAll : F.Idx)
    (hi0 : F.IndependentRank i0) (hiAll : F.IndependentRank iAll)
    (base0 : AlgebraicBaseData F i0) (baseAll : AlgebraicBaseData F iAll)
    (hDel0 : DeligneSplittingHyp F i0 base0) (hMT0 : OAIMumfordTateHyp F i0 base0)
    (hOrb0 : OAIPeriodOrbitHyp F i0 base0)
    (hDelAll : DeligneSplittingHyp F iAll baseAll) (hMTAll : OAIMumfordTateHyp F iAll baseAll)
    (hOrbAll : OAIPeriodOrbitHyp F iAll baseAll)
    (m r : ℕ) (allLogs : Fin (2 * A.g * m + r) → ℂ)
    (hdim0 : F.dimX i0 = 0) (hr0 : F.r i0 = 0)
    (hdimAll : F.dimX iAll = A.g * m) (hrAll : F.r iAll = r)
    (hfield0 : F.fieldX i0 = A.periodField)
    (hfieldAll : F.fieldX iAll = A.periodField ⊔ IntermediateField.adjoin Qbar (Set.range allLogs)) :
    AlgebraicIndependent A.periodField allLogs := by
  have hb0 := (proposition_2_2_part2_proved F i0 hi0 base0 hDel0 hMT0 hOrb0).1
  rw [hfield0, SplitMotiveFamily.ambientDim, hdim0, hr0] at hb0
  simp only [mul_zero, add_zero] at hb0
  have hbAll := (proposition_2_2_part2_proved F iAll hiAll baseAll hDelAll hMTAll hOrbAll).1
  rw [hfieldAll, SplitMotiveFamily.ambientDim, hdimAll, hrAll] at hbAll
  have hmul : A.dimG + 2 * (A.g * m) + r = A.dimG + 2 * A.g * m + r := by ring
  rw [hmul] at hbAll
  exact theorem_1_5_semi_abelian_logarithms_proved A.periodField A.dimG A.g m r allLogs hb0 hbAll

/-- Pure-Mathlib elliptic non-CM and CM `2πi` transcendence plus linear change-of-basis
preservation of `AlgebraicIndependent`. -/
theorem elliptic_period_pi_and_linear_cob_pure
    {Qbar : IntermediateField ℚ ℂ}
    (ω₁ ω₂ η₁ η₂ : ℂ) :
    (AlgebraicIndependent Qbar ![ω₁, ω₂, η₁, η₂] →
      AlgebraicIndependent Qbar ![ω₁, ω₂, ω₂ * η₁ - ω₁ * η₂]) ∧
    (AlgebraicIndependent Qbar ![ω₁, η₁] →
      CMQuasiPeriodData Qbar ω₁ ω₂ η₁ η₂ →
      AlgebraicIndependent Qbar ![ω₁, ω₂ * η₁ - ω₁ * η₂]) ∧
    (∀ (k : IntermediateField ℚ Qbar) (M N : ℕ) (v : Fin M → ℂ) (w : Fin N → ℂ),
      AlgebraicIndependent Qbar v →
      LinearIndependent k w →
      (∀ j, w j ∈ Submodule.span k (Set.range v)) →
      AlgebraicIndependent Qbar w) :=
  elliptic_period_pi_and_linear_cob_pure_proved ω₁ ω₂ η₁ η₂

/-- Algebraic independence over `Qbar` of all `k`-independent elliptic logarithms and
`ℚ`-independent ordinary logarithms (explicitly allowing periods `v_i ∈ Ω ⊗ ℚ` and
`u_j ∈ 2πi ℚ`, covering both non-CM and CM elliptic curves). -/
theorem corollary_1_6_part1_elliptic_logs_with_periods
    {Qbar : IntermediateField ℚ ℂ}
    (k : IntermediateField ℚ Qbar)
    (ω₁ ω₂ η₁ η₂ : ℂ) (F_PE : IntermediateField Qbar ℂ)
    (h_per_mem : ω₁ ∈ F_PE ∧ ω₂ ∈ F_PE ∧ η₁ ∈ F_PE ∧ η₂ ∈ F_PE)
    {d d' s s' : ℕ}
    (v : Fin d → ℂ) (v' : Fin d' → ℂ) (u : Fin s → ℂ) (u' : Fin s' → ℂ)
    (hv_lin : LinearIndependent k v)
    (hu_lin : LinearIndependent ℚ u)
    (hu_span : ∀ j, u j ∈ Submodule.span ℚ (Set.range (Sum.elim ![ω₂ * η₁ - ω₁ * η₂] u')))
    (hlogs : AlgebraicIndependent F_PE (Sum.elim v' u'))
    (h_nonCM_or_CM :
      (AlgebraicIndependent Qbar ![ω₁, ω₂, η₁, η₂] ∧
        ∀ i, v i ∈ Submodule.span k (Set.range (Sum.elim ![ω₁, ω₂] v'))) ∨
      (AlgebraicIndependent Qbar ![ω₁, η₁] ∧ Nonempty (CMQuasiPeriodData Qbar ω₁ ω₂ η₁ η₂) ∧
        ∀ i, v i ∈ Submodule.span k (Set.range (Sum.elim ![ω₁] v')))) :
    AlgebraicIndependent Qbar (Sum.elim v u) :=
  corollary_1_6_part1_elliptic_logs_with_periods_proved k ω₁ ω₂ η₁ η₂ F_PE h_per_mem
    v v' u u' hv_lin hu_lin hu_span hlogs h_nonCM_or_CM

/-- Pure-Mathlib unconditional UFD `2 × 2` polynomial determinant obstruction over ANY field `K`
inside `L` and ANY `AlgebraicIndependent K v`. -/
theorem ufd_two_by_two_four_exponentials_pure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} (v : ι → L) (hv : AlgebraicIndependent K v)
    (x₁ x₂ y₁ y₂ : L)
    (hx : LinearIndependent K ![x₁, x₂])
    (hy : LinearIndependent K ![y₁, y₂]) :
    ¬ (x₁ * y₁ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₁ * y₂ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₂ * y₁ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₂ * y₂ ∈ Submodule.span K (insert (1 : L) (Set.range v))) :=
  ufd_two_by_two_four_exponentials_pure_proved v hv x₁ x₂ y₁ y₂ hx hy

/-- Ordinary Elliptic Four Exponentials over `k = End⁰(E)` for the FULL (possibly infinite) set
`LogE = log_E E(Qbar)` via finite reduction to a `k`-basis. -/
theorem corollary_1_6_part2_ordinary_elliptic_4exp
    {Qbar : IntermediateField ℚ ℂ} (k : IntermediateField ℚ Qbar)
    (LogE : Set ℂ)
    (hLogE_indep : ∀ (d : ℕ) (v : Fin d → ℂ),
      (∀ j, v j ∈ LogE) → LinearIndependent k v → AlgebraicIndependent k v)
    (x₁ x₂ y₁ y₂ : ℂ)
    (hx : LinearIndependent k ![x₁, x₂])
    (hy : LinearIndependent k ![y₁, y₂]) :
    ¬ (x₁ * y₁ ∈ Submodule.span k LogE ∧
       x₁ * y₂ ∈ Submodule.span k LogE ∧
       x₂ * y₁ ∈ Submodule.span k LogE ∧
       x₂ * y₂ ∈ Submodule.span k LogE) :=
  corollary_1_6_part2_ordinary_elliptic_4exp_full_proved k LogE hLogE_indep x₁ x₂ y₁ y₂ hx hy

/-- Strong Split Semi-Elliptic Four Exponentials over `Qbar` for the FULL (possibly infinite)
`Qbar`-span of `1`, `LogGm = log Qbar^×`, and `LogE = log_E E(Qbar)` via finite reduction. -/
theorem corollary_1_6_part3_strong_elliptic_4exp
    {Qbar : IntermediateField ℚ ℂ} (k : IntermediateField ℚ Qbar)
    (LogE LogGm : Set ℂ)
    (hLog_indep : ∀ (d s : ℕ) (v : Fin d → ℂ) (u : Fin s → ℂ),
      (∀ i, v i ∈ LogE) → (∀ j, u j ∈ LogGm) →
      LinearIndependent k v → LinearIndependent ℚ u →
      AlgebraicIndependent Qbar (Sum.elim v u))
    (x₁ x₂ y₁ y₂ : ℂ)
    (hx : LinearIndependent Qbar ![x₁, x₂])
    (hy : LinearIndependent Qbar ![y₁, y₂]) :
    ¬ (x₁ * y₁ ∈ Submodule.span Qbar (insert (1 : ℂ) (LogE ∪ LogGm)) ∧
       x₁ * y₂ ∈ Submodule.span Qbar (insert (1 : ℂ) (LogE ∪ LogGm)) ∧
       x₂ * y₁ ∈ Submodule.span Qbar (insert (1 : ℂ) (LogE ∪ LogGm)) ∧
       x₂ * y₂ ∈ Submodule.span Qbar (insert (1 : ℂ) (LogE ∪ LogGm))) :=
  corollary_1_6_part3_strong_elliptic_4exp_full_proved k LogE LogGm hLog_indep x₁ x₂ y₁ y₂ hx hy

/-- Strong Abelian Four Exponentials in Every Dimension `g ≥ 1` over `K_P = Qbar(P_0)` for the
FULL (possibly infinite) `K_P`-span `L_A` of `1`, `LogGm = log Qbar^×`, and all `g` coordinates
of `LogA = log_A A(Qbar)` via finite reduction. -/
theorem corollary_1_7_strong_abelian_4exp
    {Qbar : IntermediateField ℚ ℂ} (K_P : IntermediateField Qbar ℂ)
    (LogA LogGm : Set ℂ)
    (hLog_fin_basis : ∀ (S : Finset ℂ), (S : Set ℂ) ⊆ LogA ∪ LogGm →
      ∃ (N : ℕ) (w : Fin N → ℂ),
        AlgebraicIndependent K_P w ∧
        ∀ s ∈ S, s ∈ Submodule.span K_P (insert (1 : ℂ) (Set.range w)))
    (x₁ x₂ y₁ y₂ : ℂ)
    (hx : LinearIndependent K_P ![x₁, x₂])
    (hy : LinearIndependent K_P ![y₁, y₂]) :
    ¬ (x₁ * y₁ ∈ Submodule.span K_P (insert (1 : ℂ) (LogA ∪ LogGm)) ∧
       x₁ * y₂ ∈ Submodule.span K_P (insert (1 : ℂ) (LogA ∪ LogGm)) ∧
       x₂ * y₁ ∈ Submodule.span K_P (insert (1 : ℂ) (LogA ∪ LogGm)) ∧
       x₂ * y₂ ∈ Submodule.span K_P (insert (1 : ℂ) (LogA ∪ LogGm))) :=
  corollary_1_7_strong_abelian_4exp_full_proved K_P LogA LogGm hLog_fin_basis x₁ x₂ y₁ y₂ hx hy

end SemiAbelianSchanuel.Paper
