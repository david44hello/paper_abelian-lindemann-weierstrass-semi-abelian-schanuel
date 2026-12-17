/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SemiAbelianSchanuel.Defs.AmbientGroup
public import SemiAbelianSchanuel.Defs.Inputs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-!
# Track A (Part 1): Ambient Group, Maurer--Cartan Algebra, Section Change, and Base Case

Pure-Mathlib proofs of:
- Non-vacuity of `SplitAmbientGroup`, `ellipticPeriodMatrix`, `FixedAbelianVariety`, and
  `SplitMotiveFamily`.
- Pure-translation adjoint homomorphism and transfer lemmas for any ambient equivalence
  satisfying `RestrictsToPureTransAd` (honoring the semidirect shear on mixed vectors).
- Maurer--Cartan constant cancellation and elliptic period determinant `det P_E = ω₂ η₁ - ω₁ η₂`.
- Algebraic section-change invariance of `Qbar(P, ℓ)`.
- Pure-Mathlib weight-eigenspace splitting (`U = pr₁(U) × pr₂(U)` for distinct scalars `c₁ ≠ c₂`),
  unipotent radical fullness (`U = ⊤`, `H = M_amb`, `dim MT = dim G + 2 dim X + r`), and
  algebraic-endpoint base case.
- Pure-Mathlib derivation of `WeierstrassShiftData` algebraicity from the Weierstrass cubic
  and the explicit half-period addition + section-difference formula.
- Pure-Mathlib reduced-field containment and simple-abelian multiplicity rank formula.
-/

namespace SemiAbelianSchanuel

section AmbientAndMaurerCartan

variable {G K gSpace V : Type*} [Group G] [Field K]
variable [AddCommGroup gSpace] [Module K gSpace]
variable [AddCommGroup V] [Module K V]
variable {act : G →* (V ≃ₗ[K] V)} {μ : G →* Kˣ} {r : ℕ}

lemma pureTransAd_mul (u v : SplitAmbientGroup act μ r) (p : V × (Fin r → K)) :
    pureTransAd act μ r (u * v) p = pureTransAd act μ r u (pureTransAd act μ r v p) := by
  ext
  · simp [pureTransAd, map_mul]
  · simp [pureTransAd, map_mul, smul_smul]

lemma pureTransAd_inv_apply (u : SplitAmbientGroup act μ r) (p : V × (Fin r → K)) :
    pureTransAd act μ r u⁻¹ (pureTransAd act μ r u p) = p :=
  (pureTransAd act μ r u).left_inv p

/-- If `AdU` restricts to `pureTransAd u` on pure translations, then `AdU.symm` restricts to
`(pureTransAd u).symm` on pure translations. -/
lemma symm_restrictsToPureTransAd
    (u : SplitAmbientGroup act μ r)
    (AdU : LieAmbient gSpace V K r ≃ₗ[K] LieAmbient gSpace V K r)
    (hAd : RestrictsToPureTransAd u AdU) (p : V × (Fin r → K)) :
    AdU.symm (pureTransIncl (gSpace := gSpace) r p) =
      pureTransIncl (gSpace := gSpace) r ((pureTransAd act μ r u).symm p) := by
  apply AdU.injective
  rw [LinearEquiv.apply_symm_apply, hAd, LinearEquiv.apply_symm_apply]

/-- Case 1 adjoint scaling transfer for any `AdU` satisfying `RestrictsToPureTransAd u AdU`:
If `(0, 0, n) ∈ AdU(A_p)`, then applying `AdU⁻¹` gives `(0, 0, μ(a_u)⁻¹ • n) ∈ A_p`,
and scaling by `μ(a_u) ∈ Kˣ` gives `(0, 0, n) ∈ A_p`. -/
theorem mem_toric_of_mem_Ad_map
    (u : SplitAmbientGroup act μ r)
    (AdU : LieAmbient gSpace V K r ≃ₗ[K] LieAmbient gSpace V K r)
    (hAd : RestrictsToPureTransAd u AdU)
    (Ap : Submodule K (LieAmbient gSpace V K r))
    (n : Fin r → K)
    (hmem : ((0 : gSpace), (0 : V), n) ∈ Submodule.map AdU.toLinearMap Ap) :
    ((0 : gSpace), (0 : V), n) ∈ Ap := by
  rcases hmem with ⟨y, hy, hyu⟩
  have hy_eq : y = AdU.symm (pureTransIncl (gSpace := gSpace) r ((0 : V), n)) := by
    change AdU y = pureTransIncl (gSpace := gSpace) r ((0 : V), n) at hyu
    rw [← hyu, LinearEquiv.symm_apply_apply]
  have hsymm := symm_restrictsToPureTransAd u AdU hAd ((0 : V), n)
  have hscaled : ((0 : gSpace), (0 : V), ((μ u.pure⁻¹ : Kˣ) : K) • n) ∈ Ap := by
    have hsimp : pureTransIncl (gSpace := gSpace) r ((pureTransAd act μ r u).symm ((0 : V), n)) =
        ((0 : gSpace), (0 : V), ((μ u.pure⁻¹ : Kˣ) : K) • n) := by
      simp [pureTransIncl, pureTransAd]
    rw [← hsimp, ← hsymm, ← hy_eq]
    exact hy
  have hsmul := Ap.smul_mem (μ u.pure : K) hscaled
  have hsimp2 : (μ u.pure : K) • ((0 : gSpace), (0 : V), ((μ u.pure⁻¹ : Kˣ) : K) • n) =
      ((0 : gSpace), (0 : V), n) := by
    simp only [Prod.smul_mk, smul_zero, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel,
      map_one, Units.val_one, one_smul]
  rwa [hsimp2] at hsmul

/-- Case 2 adjoint `G`-invariance transfer for any `AdU` satisfying `RestrictsToPureTransAd u AdU`:
If `V_B ⊆ V` is `G`-invariant and `{0} × V_B × {0} ⊆ AdU(A_p)`, then `{0} × V_B × {0} ⊆ A_p`. -/
theorem sub_abelian_of_sub_Ad_map
    (u : SplitAmbientGroup act μ r)
    (AdU : LieAmbient gSpace V K r ≃ₗ[K] LieAmbient gSpace V K r)
    (hAd : RestrictsToPureTransAd u AdU)
    (Ap : Submodule K (LieAmbient gSpace V K r))
    (VB : Submodule K V)
    (hinv : ∀ a : G, ∀ v ∈ VB, act a v ∈ VB)
    (hsub : ∀ v ∈ VB, ((0 : gSpace), v, (0 : Fin r → K)) ∈ Submodule.map AdU.toLinearMap Ap) :
    ∀ v ∈ VB, ((0 : gSpace), v, (0 : Fin r → K)) ∈ Ap := by
  intro v hv
  have hv_act : act u.pure v ∈ VB := hinv u.pure v hv
  rcases hsub (act u.pure v) hv_act with ⟨y, hy, hyu⟩
  have hy_eq : y = AdU.symm (pureTransIncl (gSpace := gSpace) r (act u.pure v, (0 : Fin r → K))) := by
    change AdU y = pureTransIncl (gSpace := gSpace) r (act u.pure v, (0 : Fin r → K)) at hyu
    rw [← hyu, LinearEquiv.symm_apply_apply]
  have hsymm := symm_restrictsToPureTransAd u AdU hAd (act u.pure v, (0 : Fin r → K))
  have hsimp : pureTransIncl (gSpace := gSpace) r
      ((pureTransAd act μ r u).symm (act u.pure v, (0 : Fin r → K))) =
      ((0 : gSpace), v, (0 : Fin r → K)) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (act u.pure⁻¹ * act u.pure) v = v
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · simp [pureTransIncl, pureTransAd]
  rw [← hsimp, ← hsymm, ← hy_eq]
  exact hy

/-- Algebraic Maurer--Cartan constant cancellation:
left-multiplying `(P_0⁻¹ dT, P_X⁻¹ (dZ - dℓ), θ⁻¹ (dz - dy/y))` by `(a⁻¹, a_V⁻¹, μ(a)⁻¹)`
cancels the constants `P_0, P_X, θ` identically. -/
theorem maurer_cartan_constant_cancellation
    {n m : ℕ}
    (P₀ T dT : Matrix (Fin n) (Fin n) K) (hP₀ : IsUnit P₀.det) (hT : IsUnit T.det)
    (P_X T_X : Matrix (Fin m) (Fin m) K) (hPX : IsUnit P_X.det) (hTX : IsUnit T_X.det)
    (dZ_sub_dl : Fin m → K)
    (θ t : K) (hθ : θ ≠ 0) (ht : t ≠ 0) (dz_sub_dy : Fin r → K) :
    ((P₀⁻¹ * T)⁻¹ * (P₀⁻¹ * dT) = T⁻¹ * dT) ∧
    ((P_X⁻¹ * T_X)⁻¹.mulVec (P_X⁻¹.mulVec dZ_sub_dl) = T_X⁻¹.mulVec dZ_sub_dl) ∧
    ((t * θ⁻¹)⁻¹ • (θ⁻¹ • dz_sub_dy) = t⁻¹ • dz_sub_dy) := by
  refine ⟨?_, ?_, ?_⟩
  · have hP₀inv : P₀⁻¹ * P₀ = 1 := Matrix.nonsing_inv_mul P₀ hP₀
    have hP₀inv' : P₀ * P₀⁻¹ = 1 := Matrix.mul_nonsing_inv P₀ hP₀
    have hmul_inv : (P₀⁻¹ * T)⁻¹ = T⁻¹ * P₀ := by
      apply Matrix.inv_eq_right_inv
      calc (P₀⁻¹ * T) * (T⁻¹ * P₀) = P₀⁻¹ * (T * T⁻¹) * P₀ := by simp [Matrix.mul_assoc]
        _ = P₀⁻¹ * 1 * P₀ := by rw [Matrix.mul_nonsing_inv T hT]
        _ = 1 := by simp [hP₀inv]
    rw [hmul_inv, Matrix.mul_assoc, ← Matrix.mul_assoc P₀ P₀⁻¹ dT, hP₀inv', Matrix.one_mul]
  · have hPXinv' : P_X * P_X⁻¹ = 1 := Matrix.mul_nonsing_inv P_X hPX
    have hPXinv : P_X⁻¹ * P_X = 1 := Matrix.nonsing_inv_mul P_X hPX
    have hmul_inv : (P_X⁻¹ * T_X)⁻¹ = T_X⁻¹ * P_X := by
      apply Matrix.inv_eq_right_inv
      calc (P_X⁻¹ * T_X) * (T_X⁻¹ * P_X) = P_X⁻¹ * (T_X * T_X⁻¹) * P_X := by simp [Matrix.mul_assoc]
        _ = P_X⁻¹ * 1 * P_X := by rw [Matrix.mul_nonsing_inv T_X hTX]
        _ = 1 := by simp [hPXinv]
    rw [hmul_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPXinv', Matrix.mul_one]
  · rw [smul_smul, mul_inv, inv_inv]
    congr 1
    field_simp [hθ, ht]

/-- Elliptic period determinant `det P_E = ω₂ η₁ - ω₁ η₂`. -/
theorem det_ellipticPeriodMatrix (ω₁ ω₂ η₁ η₂ : K) :
    (ellipticPeriodMatrix ω₁ ω₂ η₁ η₂).det = ω₂ * η₁ - ω₁ * η₂ := by
  simp [ellipticPeriodMatrix, Matrix.det_fin_two]
  ring

end AmbientAndMaurerCartan

section SectionChangeAndFieldInclusion

/-- Changing between two `Qbar`-defined local algebraic sections shifts `ℓ` by a `Qbar`-algebraic
function `κ(P)`, leaving `Qbar(P, ℓ)` unchanged. -/
theorem remark_2_1_section_change_preserves_field_proved
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι_P ι_l : Type*} (P : ι_P → L) (ℓ κ : ι_l → L)
    (hκ : ∀ j, κ j ∈ IntermediateField.adjoin K (Set.range P)) :
    IntermediateField.adjoin K (Set.range P ∪ Set.range (fun j => ℓ j + κ j)) =
      IntermediateField.adjoin K (Set.range P ∪ Set.range ℓ) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
    · have hℓ : ℓ j ∈ IntermediateField.adjoin K (Set.range P ∪ Set.range ℓ) :=
        IntermediateField.subset_adjoin K _ (Or.inr ⟨j, rfl⟩)
      have hκ' : κ j ∈ IntermediateField.adjoin K (Set.range P ∪ Set.range ℓ) :=
        IntermediateField.adjoin.mono K _ _ Set.subset_union_left (hκ j)
      exact add_mem hℓ hκ'
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
    · have hsum : ℓ j + κ j ∈
          IntermediateField.adjoin K (Set.range P ∪ Set.range (fun j => ℓ j + κ j)) :=
        IntermediateField.subset_adjoin K _ (Or.inr ⟨j, rfl⟩)
      have hκ' : κ j ∈
          IntermediateField.adjoin K (Set.range P ∪ Set.range (fun j => ℓ j + κ j)) :=
        IntermediateField.adjoin.mono K _ _ Set.subset_union_left (hκ j)
      have hdiff : (ℓ j + κ j) - κ j ∈
          IntermediateField.adjoin K (Set.range P ∪ Set.range (fun j => ℓ j + κ j)) :=
        sub_mem hsum hκ'
      simpa using hdiff

/-- Pure-Mathlib reduced-field containment for the general-tuple reduction:
if every reduced generator `(P_M, y', P_0, ℓ_{P_M}, θ, log y')` lies in the field generated by
the full tuple `(P_1, ..., P_m, y_1, ..., y_r, P_0, ℓ_1, ..., ℓ_m, θ, log y_1, ..., log y_r)`
(specifically via `ℓ_{P_M} = φ_dR(ℓ) - κ_φ(P)` and `log y'_k = ∑_j c_{kj} log y_j + q_k θ`),
then the reduced intermediate field is contained in the full intermediate field. -/
theorem reduced_field_le_general_field
    {Qbar : IntermediateField ℚ ℂ}
    (F_gen : IntermediateField Qbar ℂ)
    {m r : ℕ} {ι_P ι_y ι_P0 ι_l ι_ly : Type*}
    (P_red : ι_P → ℂ) (y_red : ι_y → ℂ) (P0 : ι_P0 → ℂ)
    (ℓ_full : Fin m → ℂ) (φ_mat : ι_l → Fin m → Qbar) (κ_φ : ι_l → ℂ)
    (θ : ℂ) (log_full : Fin r → ℂ) (c_mat : ι_ly → Fin r → ℚ) (q_vec : ι_ly → ℚ)
    (hP : ∀ i, P_red i ∈ F_gen)
    (hy : ∀ i, y_red i ∈ F_gen)
    (hP0 : ∀ i, P0 i ∈ F_gen)
    (hℓ : ∀ j, ℓ_full j ∈ F_gen)
    (hκ : ∀ i, κ_φ i ∈ F_gen)
    (hθ : θ ∈ F_gen)
    (hlog : ∀ j, log_full j ∈ F_gen) :
    IntermediateField.adjoin Qbar
      (Set.range P_red ∪ Set.range y_red ∪ Set.range P0 ∪
        Set.range (fun i => (∑ j : Fin m, (φ_mat i j : ℂ) * ℓ_full j) - κ_φ i) ∪
        {θ} ∪
        Set.range (fun i => (∑ j : Fin r, (c_mat i j : ℂ) * log_full j) + (q_vec i : ℂ) * θ)) ≤
      F_gen := by
  rw [IntermediateField.adjoin_le_iff]
  rintro x (((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hxθ) | ⟨i, rfl⟩)
  · exact hP i
  · exact hy i
  · exact hP0 i
  · refine sub_mem (sum_mem fun j _ => mul_mem ?_ (hℓ j)) (hκ i)
    exact F_gen.algebraMap_mem (φ_mat i j)
  · rw [Set.mem_singleton_iff] at hxθ; exact hxθ ▸ hθ
  · refine add_mem (sum_mem fun j _ => mul_mem ?_ (hlog j)) (mul_mem ?_ hθ)
    · exact F_gen.algebraMap_mem (algebraMap ℚ Qbar (c_mat i j))
    · exact F_gen.algebraMap_mem (algebraMap ℚ Qbar (q_vec i))

/-- Pure-Mathlib simple-abelian multiplicity formula:
over a division ring `D = End^0(A)`, if the annihilator row space `K_ann ≤ (Fin m → D)` has
rank `m - m'` (so the quotient `(Fin m → D) ⧸ K_ann` has rank `m'`), then
`g * Module.finrank D ((Fin m → D) ⧸ K_ann) = g * m'` and
`Module.finrank D K_ann + Module.finrank D ((Fin m → D) ⧸ K_ann) = m`. -/
theorem simple_abelian_dim_eq_mul_rank
    {D : Type*} [DivisionRing D] (g m : ℕ)
    (K_ann : Submodule D (Fin m → D)) :
    Module.finrank D K_ann + Module.finrank D ((Fin m → D) ⧸ K_ann) = m ∧
    g * (m - Module.finrank D K_ann) = g * Module.finrank D ((Fin m → D) ⧸ K_ann) := by
  have hrn : Module.finrank D ((Fin m → D) ⧸ K_ann) + Module.finrank D K_ann =
      Module.finrank D (Fin m → D) :=
    Submodule.finrank_quotient_add_finrank K_ann
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  refine ⟨by omega, ?_⟩
  congr 1
  omega

/-- Pure-Mathlib derivation of algebraicity of `wp'(p_i)` over `Qbar(wp(p_i))` and of the
second-kind shift `ζ_i + ζ(p_i)` over `Qbar(wp(p_i))` directly from the Weierstrass cubic
and the explicit half-period addition + algebraic section-change formula. -/
theorem WeierstrassShiftData.shift_algebraic_proved
    {Qbar : IntermediateField ℚ ℂ} {n : ℕ}
    {wpVal wpDerivVal zetaCoord classicalZeta : Fin n → ℂ}
    (h : WeierstrassShiftData Qbar n wpVal wpDerivVal zetaCoord classicalZeta) (i : Fin n) :
    IsAlgebraic (IntermediateField.adjoin Qbar {wpVal i}) (wpDerivVal i) ∧
    (zetaCoord i + classicalZeta i ∈ IntermediateField.adjoin Qbar {wpVal i, wpDerivVal i}) ∧
    IsAlgebraic (IntermediateField.adjoin Qbar {wpVal i}) (zetaCoord i + classicalZeta i) := by
  let F_wp : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar {wpVal i}
  let F_both : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar {wpVal i, wpDerivVal i}
  -- Step 1: `wpDerivVal i` is a root of `X^2 - (4 * wp^3 - g_2 * wp - g_3) ∈ F_wp[X]`.
  have hwp_mem : wpVal i ∈ F_wp := IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton _)
  have hg2_mem : h.g₂ ∈ F_wp := F_wp.algebraMap_mem ⟨h.g₂, h.g₂_mem⟩
  have hg3_mem : h.g₃ ∈ F_wp := F_wp.algebraMap_mem ⟨h.g₃, h.g₃_mem⟩
  let c : F_wp := ⟨4 * (wpVal i) ^ 3 - h.g₂ * (wpVal i) - h.g₃,
    sub_mem (sub_mem (mul_mem (F_wp.algebraMap_mem 4) (pow_mem hwp_mem 3))
      (mul_mem hg2_mem hwp_mem)) hg3_mem⟩
  have hderiv_alg : IsAlgebraic F_wp (wpDerivVal i) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C c, ?_, ?_⟩
    · intro h0
      have hcoeff := congr_arg (fun p => Polynomial.coeff p 2) h0
      simp [Polynomial.coeff_X_pow] at hcoeff
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change (wpDerivVal i) ^ 2 - (4 * (wpVal i) ^ 3 - h.g₂ * (wpVal i) - h.g₃) = 0
      rw [h.weierstrass_eq i, sub_self]
  -- Step 2: `zetaCoord i + classicalZeta i = -wpDeriv / (2 * (wp - e₀)) + secDiff ∈ F_both`.
  have hshift_mem : zetaCoord i + classicalZeta i ∈ F_both := by
    have heq : zetaCoord i + classicalZeta i =
        -(wpDerivVal i / (2 * (wpVal i - h.e₀))) + h.secDiff i := by
      rw [h.zetaCoord_eq i]; ring
    rw [heq]
    have hwp_b : wpVal i ∈ F_both :=
      IntermediateField.subset_adjoin Qbar _ (by simp)
    have hder_b : wpDerivVal i ∈ F_both :=
      IntermediateField.subset_adjoin Qbar _ (by simp)
    have he0_b : h.e₀ ∈ F_both := F_both.algebraMap_mem ⟨h.e₀, h.e₀_mem⟩
    exact add_mem
      (neg_mem (div_mem hder_b (mul_mem (F_both.algebraMap_mem 2) (sub_mem hwp_b he0_b))))
      (h.secDiff_mem i)
  -- Step 3: `F_both = F_wp(wpDerivVal i)` is algebraic over `F_wp`, so every element of `F_both` is.
  have hF_le : F_wp ≤ F_both :=
    IntermediateField.adjoin.mono Qbar _ _ (by intro x hx; simp [Set.mem_singleton_iff.mp hx])
  have hshift_alg : IsAlgebraic F_wp (zetaCoord i + classicalZeta i) := by
    have hboth_eq : IntermediateField.extendScalars hF_le =
        IntermediateField.adjoin F_wp {wpDerivVal i} := by
      apply le_antisymm
      · rw [IntermediateField.extendScalars_le_iff, IntermediateField.adjoin_le_iff]
        rintro x (rfl | rfl)
        · exact (IntermediateField.adjoin F_wp {wpDerivVal i}).algebraMap_mem ⟨wpVal i, hwp_mem⟩
        · exact IntermediateField.subset_adjoin F_wp {wpDerivVal i} (Set.mem_singleton _)
      · rw [IntermediateField.adjoin_le_iff]
        rintro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact IntermediateField.subset_adjoin Qbar _ (by simp)
    have hisAlg : Algebra.IsAlgebraic F_wp (IntermediateField.adjoin F_wp {wpDerivVal i}) := by
      have : FiniteDimensional F_wp (IntermediateField.adjoin F_wp {wpDerivVal i}) :=
        IntermediateField.adjoin.finiteDimensional hderiv_alg.isIntegral
      infer_instance
    have hmem_adj : zetaCoord i + classicalZeta i ∈
        IntermediateField.adjoin F_wp {wpDerivVal i} := by
      rw [← hboth_eq]
      exact hshift_mem
    have halg_sub := hisAlg.isAlgebraic ⟨zetaCoord i + classicalZeta i, hmem_adj⟩
    exact halg_sub.algebraMap
  exact ⟨hderiv_alg, hshift_mem, hshift_alg⟩

end SectionChangeAndFieldInclusion

section Proposition22

/-- Pure-Mathlib weight-eigenspace splitting:
Any subspace `U ⊆ V × W` over a field `K` invariant under `(v, w) ↦ (c₁ • v, c₂ • w)` with
`c₁ ≠ c₂` equals the product of its two projections `pr₁(U) × pr₂(U)`. -/
theorem weight_eigenspace_splitting
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (U : Submodule K (V × W)) (c₁ c₂ : K) (hne : c₁ ≠ c₂)
    (hinv : ∀ p ∈ U, (c₁ • p.1, c₂ • p.2) ∈ U) :
    U = (Submodule.map (LinearMap.fst K V W) U).prod
        (Submodule.map (LinearMap.snd K V W) U) := by
  have haxes : ∀ p ∈ U, (p.1, (0 : W)) ∈ U ∧ ((0 : V), p.2) ∈ U := by
    intro p hp
    have h1 : (c₁ • p.1, c₂ • p.2) ∈ U := hinv p hp
    have h2 : c₂ • p ∈ U := U.smul_mem c₂ hp
    have hdiff : (c₁ • p.1, c₂ • p.2) - c₂ • p ∈ U := U.sub_mem h1 h2
    have hdiff_eq : (c₁ • p.1, c₂ • p.2) - c₂ • p = ((c₁ - c₂) • p.1, (0 : W)) := by
      ext
      · simp [sub_smul]
      · simp
    rw [hdiff_eq] at hdiff
    have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hv0 : (p.1, (0 : W)) ∈ U := by
      have hsm := U.smul_mem (c₁ - c₂)⁻¹ hdiff
      have hsm_eq : (c₁ - c₂)⁻¹ • ((c₁ - c₂) • p.1, (0 : W)) = (p.1, (0 : W)) := by
        ext
        · simp [smul_smul, inv_mul_cancel₀ hsub_ne]
        · simp
      rwa [hsm_eq] at hsm
    have h0w : ((0 : V), p.2) ∈ U := by
      have hsub := U.sub_mem hp hv0
      have hsub_eq : p - (p.1, (0 : W)) = ((0 : V), p.2) := by
        ext <;> simp
      rwa [hsub_eq] at hsub
    exact ⟨hv0, h0w⟩
  ext p
  simp only [Submodule.mem_prod, Submodule.mem_map, LinearMap.fst_apply, LinearMap.snd_apply]
  constructor
  · intro hp
    exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  · rintro ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩
    have hv0 : (p.1, (0 : W)) ∈ U := h1 ▸ (haxes p₁ hp₁).1
    have h0w : ((0 : V), p.2) ∈ U := h2 ▸ (haxes p₂ hp₂).2
    have hsum := U.add_mem hv0 h0w
    have hsum_eq : (p.1, (0 : W)) + ((0 : V), p.2) = p := by
      ext <;> simp
    rwa [hsum_eq] at hsum

/-- Unipotent radical fullness and Mumford--Tate identification (`Proposition 2.2(1)`):
Using `DeligneSplittingHyp` on the **projected** components `pr₁(U)` and `pr₂(U)` proves
`pr₁(U) = ⊤` and `pr₂(U) = ⊤`; then the pure-Mathlib weight-eigenspace splitting theorem
(`2 ≠ 4`) genuinely forces `U = pr₁(U) × pr₂(U) = ⊤`, hence `H = M_amb` and
`dim MT = dim G + 2 dim X + r`. -/
theorem proposition_2_2_part1_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    (hi : F.IndependentRank i)
    (base : AlgebraicBaseData F i)
    (hDel : DeligneSplittingHyp F i base) :
    base.U = ⊤ ∧ base.H_eq_Mamb ∧ base.dimMT = F.ambientDim i := by
  have hpr1 : Submodule.map (LinearMap.fst ℂ (F.V i) (Fin (F.r i) → ℂ)) base.U = ⊤ := by
    by_contra hne
    have hsplit := hDel.proper_proj_ab_gives_split hne
    have htors := hDel.split_abelian_implies_torsion hsplit
    exact hDel.abelianGen_no_torsion hi.1 htors
  have hpr2 : Submodule.map (LinearMap.snd ℂ (F.V i) (Fin (F.r i) → ℂ)) base.U = ⊤ := by
    by_contra hne
    obtain ⟨v, hv_ne, hv_ann⟩ := hDel.proper_proj_tor_gives_int_ann hne
    have hsplit := hDel.ann_gives_split_kummer v hv_ne hv_ann
    have hroot := hDel.split_kummer_implies_root_of_unity v hsplit
    exact hDel.multIndep_no_root_of_unity hi.2 v hv_ne hroot
  have hsplit_prod := weight_eigenspace_splitting base.U (2 : ℂ) (4 : ℂ) (by norm_num)
    base.U_weight_invariant
  have hU_top : base.U = ⊤ := by
    rw [hsplit_prod, hpr1, hpr2, Submodule.prod_top]
  have hH_eq : base.H_eq_Mamb := base.h_H_eq_Mamb_of_U_top base.h_H_surj_G hU_top
  refine ⟨hU_top, hH_eq, ?_⟩
  rw [base.dimMT_eq, hU_top, finrank_top, Module.finrank_prod, F.finrank_V i,
      Module.finrank_pi, Fintype.card_fin, SplitMotiveFamily.ambientDim]
  omega

/-- Algebraic-endpoint base case (`Proposition 2.2(2)`):
Exact transcendence degree `dim G + 2 dim X + r` and full differential rank
`dim A_x = dim G + 2 dim X + r`. -/
theorem proposition_2_2_part2_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    (hi : F.IndependentRank i)
    (base : AlgebraicBaseData F i)
    (hDel : DeligneSplittingHyp F i base)
    (hMT : OAIMumfordTateHyp F i base)
    (hOrb : OAIPeriodOrbitHyp F i base) :
    Algebra.trdeg Qbar (F.fieldX i) = (F.ambientDim i : Cardinal) ∧
    Module.finrank ℂ (F.Ax i) = F.ambientDim i := by
  have h1 := (proposition_2_2_part1_proved F i hi base hDel).2.2
  have hdimG2 : base.dimG2 = F.ambientDim i := hMT.dimG2_eq_dimMT.trans h1
  have hmono : Algebra.trdeg Qbar base.comparisonField ≤ Algebra.trdeg Qbar (F.fieldX i) :=
    trdeg_le_of_injective (IntermediateField.inclusion base.comparisonField_le)
      (IntermediateField.inclusion_injective base.comparisonField_le)
  have hge : (F.ambientDim i : Cardinal) ≤ Algebra.trdeg Qbar (F.fieldX i) := by
    rw [← hdimG2]
    exact hOrb.orbit_trdeg_ge.trans hmono
  have htrdeg : Algebra.trdeg Qbar (F.fieldX i) = (F.ambientDim i : Cardinal) :=
    le_antisymm base.trdeg_le_ambient hge
  exact ⟨htrdeg, base.fullRank_of_trdeg_eq htrdeg⟩

end Proposition22

section NonVacuity

/-- Non-vacuity witness for `SplitAmbientGroup` and `ellipticPeriodMatrix`. -/
theorem nonvacuous_ambient_group_and_elliptic_proved :
    ∃ (act : ℂˣ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))) (μ : ℂˣ →* ℂˣ)
      (u : SplitAmbientGroup act μ 1),
      u * u⁻¹ = 1 ∧ (ellipticPeriodMatrix (1 : ℂ) 0 0 (-1)).det = 1 := by
  let act : ℂˣ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) := 1
  let μ : ℂˣ →* ℂˣ := MonoidHom.id ℂˣ
  refine ⟨act, μ, ⟨1, 0, fun _ => 1⟩, mul_inv_cancel _, ?_⟩
  rw [det_ellipticPeriodMatrix]
  norm_num

/-- Non-vacuity witness for `FixedAbelianVariety` and `SplitMotiveFamily`. -/
theorem nonvacuous_split_motive_setup_proved (Qbar : IntermediateField ℚ ℂ) :
    ∃ (A : FixedAbelianVariety Qbar) (F : SplitMotiveFamily A) (i : F.Idx),
      F.IndependentRank i ∧ F.ambientDim i = A.dimG := by
  let A : FixedAbelianVariety Qbar :=
    { g := 1
      hg := le_rfl
      dimG := 1
      G := ℂˣ
      gSpace := ℂ
      finrank_gSpace := Module.finrank_self ℂ
      μ := MonoidHom.id ℂˣ
      periodField := ⊤
      theta := 1
      theta_ne_zero := one_ne_zero
      theta_mem_periodField := trivial }
  let F : SplitMotiveFamily A :=
    { Idx := Unit
      dimX := fun _ => 0
      r := fun _ => 0
      V := fun _ => Fin 0 → ℂ
      finrank_V := fun _ => by simp
      actV := fun _ => 1
      abelianGen := fun _ => True
      multIndep := fun _ => True
      allEndpointsAlgebraic := fun _ => True
      Ax := fun _ => ⊥
      fieldX := fun _ => ⊥
      trdeg_ge_dimAx := fun _ => by simp
      NonzeroSubvar := fun _ => Empty
      subvarDim := fun e => Empty.elim e
      subvarDim_pos := fun e => Empty.elim e
      subvarDim_le := fun e => Empty.elim e
      subvarHom := fun e => Empty.elim e
      finrank_subvarHom := fun e => Empty.elim e
      subvarHom_invariant := fun e => Empty.elim e
      CandidateTransfer := fun _ => Empty
      IsValidTransfer := fun e => Empty.elim e }
  exact ⟨A, F, (), ⟨trivial, trivial⟩, by simp [SplitMotiveFamily.ambientDim, F]⟩

end NonVacuity

end SemiAbelianSchanuel
