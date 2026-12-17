/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SemiAbelianSchanuel.Defs.AmbientGroup
public import SemiAbelianSchanuel.Defs.Inputs

@[expose] public section

namespace SemiAbelianSchanuel.Paper

theorem nonvacuous_ambient_group_and_elliptic :
    ∃ (act : ℂˣ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))) (μ : ℂˣ →* ℂˣ)
      (u : SplitAmbientGroup act μ 1),
      u * u⁻¹ = 1 ∧ (ellipticPeriodMatrix (1 : ℂ) 0 0 (-1)).det = 1 := by
  sorry

theorem nonvacuous_split_motive_setup (Qbar : IntermediateField ℚ ℂ) :
    ∃ (A : FixedAbelianVariety Qbar) (F : SplitMotiveFamily A) (i : F.Idx),
      F.IndependentRank i ∧ F.ambientDim i = A.dimG := by
  sorry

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
      ∀ w ∈ VB, ((0 : gSpace), w, (0 : Fin r → K)) ∈ Ap) := by
  sorry

theorem maurer_cartan_cancellation_and_elliptic_det
    {K : Type*} [Field K] {n m r : ℕ}
    (P₀ T dT : Matrix (Fin n) (Fin n) K) (hP₀ : IsUnit P₀.det) (hT : IsUnit T.det)
    (P_X T_X : Matrix (Fin m) (Fin m) K) (hPX : IsUnit P_X.det) (hTX : IsUnit T_X.det)
    (dZ_sub_dl : Fin m → K) (θ t : K) (hθ : θ ≠ 0) (ht : t ≠ 0) (dz_sub_dy : Fin r → K)
    (ω₁ ω₂ η₁ η₂ : K) :
    ((P₀⁻¹ * T)⁻¹ * (P₀⁻¹ * dT) = T⁻¹ * dT) ∧
    ((P_X⁻¹ * T_X)⁻¹.mulVec (P_X⁻¹.mulVec dZ_sub_dl) = T_X⁻¹.mulVec dZ_sub_dl) ∧
    ((t * θ⁻¹)⁻¹ • (θ⁻¹ • dz_sub_dy) = t⁻¹ • dz_sub_dy) ∧
    (ellipticPeriodMatrix ω₁ ω₂ η₁ η₂).det = ω₂ * η₁ - ω₁ * η₂ := by
  sorry

theorem remark_2_1_section_change_preserves_field
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι_P ι_l : Type*} (P : ι_P → L) (ℓ κ : ι_l → L)
    (hκ : ∀ j, κ j ∈ IntermediateField.adjoin K (Set.range P)) :
    IntermediateField.adjoin K (Set.range P ∪ Set.range (fun j => ℓ j + κ j)) =
      IntermediateField.adjoin K (Set.range P ∪ Set.range ℓ) := by
  sorry

theorem proposition_2_2_part1_unipotent_radical
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    (hi : F.IndependentRank i)
    (base : AlgebraicBaseData F i)
    (hDel : DeligneSplittingHyp F i base) :
    base.U = ⊤ ∧ base.H_eq_Mamb ∧ base.dimMT = F.ambientDim i := by
  sorry

theorem proposition_2_2_part2_algebraic_endpoint_base
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    (hi : F.IndependentRank i)
    (base : AlgebraicBaseData F i)
    (hDel : DeligneSplittingHyp F i base)
    (hMT : OAIMumfordTateHyp F i base)
    (hOrb : OAIPeriodOrbitHyp F i base) :
    Algebra.trdeg Qbar (F.fieldX i) = (F.ambientDim i : Cardinal) ∧
    Module.finrank ℂ (F.Ax i) = F.ambientDim i := by
  sorry

theorem lemma_2_3_part1_no_toric_vector
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hq : MinimalityQuotientHyp F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (hstrict : Module.finrank ℂ (F.Ax i) < F.ambientDim i)
    (hmin : ∀ i', F.IndependentRank i' → F.dimX i' + F.r i' < F.dimX i + F.r i →
      Module.finrank ℂ (F.Ax i') = F.ambientDim i')
    (n : Fin (F.r i) → ℤ) (hn : n ≠ 0) :
    ((0 : A.gSpace), (0 : F.V i), fun k => (n k : ℂ)) ∉ F.Ax i := by
  sorry

theorem lemma_2_3_part2_no_abelian_subvariety
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hq : MinimalityQuotientHyp F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (hstrict : Module.finrank ℂ (F.Ax i) < F.ambientDim i)
    (hmin : ∀ i', F.IndependentRank i' → F.dimX i' + F.r i' < F.dimX i + F.r i →
      Module.finrank ℂ (F.Ax i') = F.ambientDim i')
    (B : F.NonzeroSubvar i) :
    ¬ (∀ v ∈ F.subvarHom B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i) := by
  sorry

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
    ((0 : A.gSpace), (0 : F.V i), fun k => (c1.n k : ℂ)) ∈ F.Ax i := by
  sorry

theorem lemma_3_2_compact_albanese_and_case2
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    {hw : F.CandidateTransfer i} {hvalid : F.IsValidTransfer hw}
    (gc : GraphClosureDichotomyData F i hw hvalid)
    (c2 : Case2AlbaneseLoopData F i gc.D) :
    (∀ γ, c2.int_dF γ = (-c2.loopHom γ, (0 : Fin (F.r i) → ℂ))) ∧
    (∀ v ∈ F.subvarHom c2.B, (v, (0 : Fin (F.r i) → ℂ)) ∈ gc.D) ∧
    (∀ v ∈ F.subvarHom c2.B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i) := by
  sorry

theorem theorem_1_1_split_semi_abelian_schanuel
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hyps : SchanuelExternalHyps F)
    (i : F.Idx) (hi : F.IndependentRank i) :
    Module.finrank ℂ (F.Ax i) = F.ambientDim i ∧
    (F.ambientDim i : Cardinal) ≤ Algebra.trdeg Qbar (F.fieldX i) := by
  sorry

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
        Algebra.trdeg Qbar F_gen) := by
  sorry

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
    ∀ (φ : HomIdx) (N : ℕ), 1 ≤ N → ¬ exp_Nφ_eq_zero φ N := by
  sorry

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
      (d₂ : Cardinal) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
      AlgebraicIndependent Qbar w) := by
  sorry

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
    AlgebraicIndependent Qbar (Sum.elim v u) := by
  sorry

theorem ufd_two_by_two_four_exponentials_pure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} (v : ι → L) (hv : AlgebraicIndependent K v)
    (x₁ x₂ y₁ y₂ : L)
    (hx : LinearIndependent K ![x₁, x₂])
    (hy : LinearIndependent K ![y₁, y₂]) :
    ¬ (x₁ * y₁ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₁ * y₂ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₂ * y₁ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₂ * y₂ ∈ Submodule.span K (insert (1 : L) (Set.range v))) := by
  sorry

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
       x₂ * y₂ ∈ Submodule.span k LogE) := by
  sorry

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
       x₂ * y₂ ∈ Submodule.span Qbar (insert (1 : ℂ) (LogE ∪ LogGm))) := by
  sorry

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
       x₂ * y₂ ∈ Submodule.span K_P (insert (1 : ℂ) (LogA ∪ LogGm))) := by
  sorry

end SemiAbelianSchanuel.Paper
