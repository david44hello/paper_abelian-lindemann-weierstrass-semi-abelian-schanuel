/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SemiAbelianSchanuel.Defs.AmbientGroup
public import SemiAbelianSchanuel.Defs.Inputs
public import SemiAbelianSchanuel.Proofs.AmbientAndBase
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Track A (Part 2): Minimality Exclusions, Zero-Residue & Compact-Albanese Dichotomy, Schanuel, and Wüstholz Non-Torsion

Pure-Mathlib proofs of:
- Explicit integer rank-`(r - 1)` kernel matrix construction (`exists_int_kernel_matrix`),
  quotient discrepancy cancellation, and abelian-generation descent within a composition-closed
  algebraic homomorphism class.
- Minimality exclusions via exact rank-nullity.
- Pure-Mathlib finite-dimensional double-annihilation `(D^⊥)^⊥ = D`.
- Derivation of `{0} × D ⊆ Ad(u) A_p` from the raw differential identity `dF = Ad(u)(ω - u⁻¹ du)`.
- General zero-residue theorem (allowing zero valuation) + Case 1 elimination.
- Compact-Albanese loop-integral containment + Case 2 elimination.
- Full strong-induction proof of Split Semi-Abelian Schanuel and General-Tuple Schanuel.
- Wüstholz non-torsion deduction quantified over all homomorphisms and positive integers `N ≥ 1`.
-/

namespace SemiAbelianSchanuel

section IntegerKernelMatrix

/-- Explicit construction of an `(r - 1) × r` integer matrix `L` with `ker_ℂ(L) = ℂ · n` for any
nonzero integer vector `n ∈ ℤ^r`. When `r = 1`, `L` is the empty `0 × 1` matrix. -/
theorem exists_int_kernel_matrix {r : ℕ} (n : Fin r → ℤ) (hn : n ≠ 0) :
    ∃ L : Matrix (Fin (r - 1)) (Fin r) ℤ,
      LinearMap.ker (Matrix.mulVecLin (L.map (Int.cast : ℤ → ℂ))) =
        Submodule.span ℂ {fun k => (n k : ℂ)} := by
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    subst hr0
    exact hn (funext fun k => Fin.elim0 k)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
  have hex : ∃ j₀ : Fin (m + 1), n j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hn (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hj₀C : (n j₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
  let L : Matrix (Fin m) (Fin (m + 1)) ℤ :=
    Matrix.of fun i k =>
      if k = j₀.succAbove i then n j₀
      else if k = j₀ then -n (j₀.succAbove i)
      else 0
  refine ⟨L, ?_⟩
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v j₀ / (n j₀ : ℂ), ?_⟩
    funext k
    by_cases hk : k = j₀
    · subst hk
      simp [div_mul_cancel₀ _ hj₀C]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      have hrow := congr_fun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hrow
      have hne : j₀.succAbove i ≠ j₀ := Fin.succAbove_ne j₀ i
      have hsum : (∑ l : Fin (m + 1), (L i l : ℂ) * v l) =
          (n j₀ : ℂ) * v (j₀.succAbove i) + (-(n (j₀.succAbove i) : ℂ)) * v j₀ := by
        rw [Finset.sum_eq_add (j₀.succAbove i) j₀ hne]
        · simp [L, hne.symm]
        · rintro l _ ⟨hl1, hl2⟩
          simp [L, hl1, hl2]
        · intro h1; exact absurd (Finset.mem_univ _) h1
        · intro h2; exact absurd (Finset.mem_univ _) h2
      rw [hsum] at hrow
      have hmul : (n j₀ : ℂ) * v (j₀.succAbove i) = (n (j₀.succAbove i) : ℂ) * v j₀ := by
        linear_combination hrow
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hj₀C]
      linear_combination -hmul
  · rintro ⟨c, rfl⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    have hne : j₀.succAbove i ≠ j₀ := Fin.succAbove_ne j₀ i
    rw [Finset.sum_eq_add (j₀.succAbove i) j₀ hne]
    · simp [L, hne.symm]
      ring
    · rintro l _ ⟨hl1, hl2⟩
      simp [L, hl1, hl2]
    · intro h1; exact absurd (Finset.mem_univ _) h1
    · intro h2; exact absurd (Finset.mem_univ _) h2

/-- Quotient discrepancy cancellation:
if `φ_dR ∘ P_X = P_{X'} ∘ φ_*`, `Z' = φ_dR Z - κ`, and `ℓ' = φ_dR ℓ - κ`, then
`P_{X'}⁻¹ (Z' - ℓ') = φ_* (P_X⁻¹ (Z - ℓ))`. -/
theorem quotient_discrepancy_compatibility
    {K V V' : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (PX : V ≃ₗ[K] V) (PX' : V' ≃ₗ[K] V')
    (φ_dR φ_star : V →ₗ[K] V')
    (hcompat : ∀ v, φ_dR (PX v) = PX' (φ_star v))
    (Z ℓ : V) (κ : V') :
    PX'.symm ((φ_dR Z - κ) - (φ_dR ℓ - κ)) = φ_star (PX.symm (Z - ℓ)) := by
  have hsub : (φ_dR Z - κ) - (φ_dR ℓ - κ) = φ_dR (Z - ℓ) := by
    rw [map_sub]
    abel
  rw [hsub]
  apply PX'.injective
  rw [LinearEquiv.apply_symm_apply, ← hcompat, LinearEquiv.apply_symm_apply]

/-- Abelian generation descends along any surjective algebraic homomorphism `φ : X ↠ X'`
within a composition-closed class of algebraic homomorphisms. -/
theorem abelian_generation_quotient
    {X X' X'' : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup X'']
    (IsAlg_XX'' : (X →+ X'') → Prop) (IsAlg_X'X'' : (X' →+ X'') → Prop)
    (φ : X →+ X') (hφ : Function.Surjective φ)
    (hcomp : ∀ h, IsAlg_X'X'' h → IsAlg_XX'' (h.comp φ))
    (P : X)
    (hgen : ∀ (ψ : X →+ X''), IsAlg_XX'' ψ → ∀ (N : ℕ), 0 < N → ψ (N • P) = 0 → ψ = 0) :
    ∀ (h : X' →+ X''), IsAlg_X'X'' h → ∀ (N : ℕ), 0 < N → h (N • φ P) = 0 → h = 0 := by
  intro h hh N hN hkill
  have hcomp_kill : (h.comp φ) (N • P) = 0 := by
    rw [AddMonoidHom.comp_apply, map_nsmul]
    exact hkill
  have hcomp_zero : h.comp φ = 0 := hgen (h.comp φ) (hcomp h hh) N hN hcomp_kill
  ext x'
  rcases hφ x' with ⟨x, rfl⟩
  exact DFunLike.congr_fun hcomp_zero x

end IntegerKernelMatrix

section PureMathlibLinearHelpers

/-- Pure-Mathlib finite-dimensional double-annihilation `(D^⊥)^⊥ = D`. -/
theorem mem_of_dualAnnihilator_kill
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (D : Submodule K W) (v : W)
    (hkill : ∀ φ ∈ Submodule.dualAnnihilator D, φ v = 0) :
    v ∈ D := by
  by_contra hv
  let qv : W ⧸ D := Submodule.mkQ D v
  have hqv_ne : qv ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero D).mp h0)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span K {qv})
  let proj : (W ⧸ D) →ₗ[K] Submodule.span K {qv} := Submodule.projectionOnto _ _ hC
  let e : K ≃ₗ[K] LinearMap.range (LinearMap.toSpanSingleton K (W ⧸ D) qv) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton K (W ⧸ D) qv |>.rangeRestrict)
      ⟨fun a b hab => by
        have h : a • qv = b • qv := congr_arg Subtype.val hab
        exact smul_left_injective K hqv_ne h,
       fun ⟨y, hy⟩ => by
        rcases Submodule.mem_span_singleton.mp (by simpa [LinearMap.range_toSpanSingleton] using hy) with ⟨a, rfl⟩
        exact ⟨a, Subtype.ext (by simp)⟩⟩
  let coord : Submodule.span K {qv} →ₗ[K] K :=
    e.symm.toLinearMap.comp
      (LinearEquiv.ofEq _ _ (by simp [LinearMap.range_toSpanSingleton])).toLinearMap
  let φ : Module.Dual K W := coord.comp (proj.comp (Submodule.mkQ D))
  have hφ_mem : φ ∈ Submodule.dualAnnihilator D := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero D).mpr hx, map_zero]
  have h0 : φ v = 0 := hkill φ hφ_mem
  have h1 : φ v = 1 := by
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    change coord (proj qv) = 1
    have hproj : proj qv = ⟨qv, Submodule.mem_span_singleton_self qv⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨qv, Submodule.mem_span_singleton_self qv⟩
    rw [hproj]
    have hval : e 1 =
        (LinearEquiv.ofEq _ _ (by simp [LinearMap.range_toSpanSingleton]))
          ⟨qv, Submodule.mem_span_singleton_self qv⟩ := by
      apply Subtype.ext
      change (1 : K) • qv = qv
      exact one_smul K qv
    exact e.symm_apply_eq.mpr hval.symm
  rw [h1] at h0
  exact one_ne_zero h0

/-- Ambient Lie algebra dimension equals `dim G + 2 * dim X + r`. -/
lemma finrank_lieAmbient
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx) :
    Module.finrank ℂ (LieAmbient A.gSpace (F.V i) ℂ (F.r i)) = F.ambientDim i := by
  simp only [LieAmbient, Module.finrank_prod, A.finrank_gSpace, F.finrank_V i,
    Module.finrank_pi, Fintype.card_fin, SplitMotiveFamily.ambientDim]
  omega

/-- Derivation of `{0} × D ⊆ Ad(u) A_p` from the raw differential identity
`(0, dF_ab, dF_tor) = Ad(u)(ω_p - u⁻¹ du)` and membership of both `ω_val` and `du_val` in `A_p`. -/
theorem derive_D_sub_AdAp
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    {hw : F.CandidateTransfer i} {hvalid : F.IsValidTransfer hw}
    (gc : GraphClosureDichotomyData F i hw hvalid)
    (q : gc.GraphPt) (d : F.V i × (Fin (F.r i) → ℂ)) (hd : d ∈ gc.D) :
    pureTransIncl (gSpace := A.gSpace) (F.r i) d ∈
      Submodule.map (gc.AdU q).toLinearMap (gc.Ap q) := by
  rw [← gc.range_dF_q q] at hd
  rcases hd with ⟨ξ, rfl⟩
  refine ⟨gc.ω_val q ξ - gc.du_val q ξ,
    (gc.Ap q).sub_mem (gc.ω_val_mem q ξ) (gc.du_val_mem q ξ), ?_⟩
  exact (gc.dF_eq_Ad_diff q ξ).symm

end PureMathlibLinearHelpers

section Lemma23

/-- Minimality exclusion (toric part): for a minimal counterexample, `(0, 0, n) ∉ A_x` for
every nonzero `n ∈ ℤ^r`. -/
theorem lemma_2_3_part1_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hq : MinimalityQuotientHyp F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (hstrict : Module.finrank ℂ (F.Ax i) < F.ambientDim i)
    (hmin : ∀ i', F.IndependentRank i' → F.dimX i' + F.r i' < F.dimX i + F.r i →
      Module.finrank ℂ (F.Ax i') = F.ambientDim i')
    (n : Fin (F.r i) → ℤ) (hn : n ≠ 0) :
    ((0 : A.gSpace), (0 : F.V i), fun k => (n k : ℂ)) ∉ F.Ax i := by
  intro hmem
  have hr_pos : 1 ≤ F.r i := by
    by_contra h0
    have hr0 : F.r i = 0 := by omega
    apply hn
    funext k
    exact Fin.elim0 (hr0 ▸ k)
  obtain ⟨L, hkerL⟩ := exists_int_kernel_matrix n hn
  obtain ⟨i', dπ, hi', hdimX', hr', hker_dπ, hmap_Ax⟩ :=
    hq.toricQuotient i hi n hn L hkerL
  have hlt : F.dimX i' + F.r i' < F.dimX i + F.r i := by omega
  have hfull' : Module.finrank ℂ (F.Ax i') = F.ambientDim i' := hmin i' hi' hlt
  let f : F.Ax i →ₗ[ℂ] LieAmbient A.gSpace (F.V i') ℂ (F.r i') := dπ.domRestrict (F.Ax i)
  have hrange : LinearMap.range f = F.Ax i' := by
    rw [← hmap_Ax]
    ext y
    simp [f, Submodule.mem_map]
  have hrn : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ (F.Ax i) :=
    LinearMap.finrank_range_add_finrank_ker f
  let v₀ : LieAmbient A.gSpace (F.V i) ℂ (F.r i) :=
    ((0 : A.gSpace), (0 : F.V i), fun k => (n k : ℂ))
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    apply hn
    funext k
    have hk := congr_fun (congr_arg (fun t => t.2.2) h0) k
    exact Int.cast_eq_zero.mp hk
  have hker_f_eq : LinearMap.ker f = Submodule.span ℂ {⟨v₀, hmem⟩} := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, f, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
    have hxker : dπ x = 0 ↔ x ∈ LinearMap.ker dπ := Iff.rfl
    rw [hxker, hker_dπ, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, congr_arg Subtype.val hc⟩
  have hfin_ker : Module.finrank ℂ (LinearMap.ker f) = 1 := by
    rw [hker_f_eq, finrank_span_singleton]
    intro h0
    exact hv₀_ne (congr_arg Subtype.val h0)
  rw [hrange, hfull', hfin_ker] at hrn
  have hamb : F.ambientDim i' + 1 = F.ambientDim i := by
    simp only [SplitMotiveFamily.ambientDim, hdimX', hr']
    omega
  omega

/-- Minimality exclusion (abelian subvariety part): for a minimal counterexample,
`{0} × H_1(B, ℂ) × {0} ⊄ A_x` for every nonzero `Qbar`-defined abelian subvariety `B ⊆ X`. -/
theorem lemma_2_3_part2_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hq : MinimalityQuotientHyp F)
    (i : F.Idx) (hi : F.IndependentRank i)
    (hstrict : Module.finrank ℂ (F.Ax i) < F.ambientDim i)
    (hmin : ∀ i', F.IndependentRank i' → F.dimX i' + F.r i' < F.dimX i + F.r i →
      Module.finrank ℂ (F.Ax i') = F.ambientDim i')
    (B : F.NonzeroSubvar i) :
    ¬ (∀ v ∈ F.subvarHom B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i) := by
  intro hsub
  obtain ⟨i', dπ, hi', hdimX', hr', hker_dπ, hmap_Ax⟩ := hq.abelianQuotient i hi B
  have hBpos : 1 ≤ F.subvarDim B := F.subvarDim_pos B
  have hlt : F.dimX i' + F.r i' < F.dimX i + F.r i := by omega
  have hfull' : Module.finrank ℂ (F.Ax i') = F.ambientDim i' := hmin i' hi' hlt
  let f : F.Ax i →ₗ[ℂ] LieAmbient A.gSpace (F.V i') ℂ (F.r i') := dπ.domRestrict (F.Ax i)
  have hrange : LinearMap.range f = F.Ax i' := by
    rw [← hmap_Ax]
    ext y
    simp [f, Submodule.mem_map]
  have hrn : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
      Module.finrank ℂ (F.Ax i) :=
    LinearMap.finrank_range_add_finrank_ker f
  let emb : F.subvarHom B →ₗ[ℂ] LinearMap.ker f :=
    { toFun := fun v =>
        ⟨⟨((0 : A.gSpace), v.1, (0 : Fin (F.r i) → ℂ)), hsub v.1 v.2⟩, by
          simp only [LinearMap.mem_ker, f, LinearMap.domRestrict_apply]
          have hmem_ker : ((0 : A.gSpace), v.1, (0 : Fin (F.r i) → ℂ)) ∈ LinearMap.ker dπ := by
            rw [hker_dπ]
            exact ⟨(v.1, 0), ⟨v.2, Submodule.zero_mem _⟩, rfl⟩
          exact hmem_ker⟩
      map_add' := fun u v => by
        ext <;> simp
      map_smul' := fun c v => by
        ext <;> simp }
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    apply Subtype.ext
    exact congr_arg (fun t => t.1.1.2.1) huv
  have hker_ge : Module.finrank ℂ (F.subvarHom B) ≤ Module.finrank ℂ (LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  rw [F.finrank_subvarHom B] at hker_ge
  rw [hrange, hfull'] at hrn
  have hamb : F.ambientDim i' + 2 * F.subvarDim B = F.ambientDim i := by
    simp only [SplitMotiveFamily.ambientDim, hr']
    omega
  omega

end Lemma23

section Lemmas31And32

/-- General Zero-Residue Lemma (allowing any divisor `E`, including zero toric valuation):
from the principal `K_X`-bundle section-change decomposition into a holomorphic pullback plus
an exact meromorphic differential, the residue of `π_X^*(s^* η_X)|_Δ` at `ξ = 0` vanishes. -/
theorem lemma_3_1_zero_residue_general
    {V : Type*} [AddCommGroup V] (d : GeneralDiskZeroResidueData V) :
    d.res_sEta = 0 := by
  rw [d.res_sEta_decomp, d.res_hol_eq_zero, d.res_exact_g_eq_zero, add_zero]

/-- Case 1 elimination from the Zero-Residue Lemma:
combining `res_sEta = 0`, `(D^⊥)^⊥ = D`, `derive_D_sub_AdAp`, and `mem_toric_of_mem_Ad_map`
drives `(0, 0, n) ∈ A_x`. -/
theorem lemma_3_1_zero_residue_and_case1_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    {hw : F.CandidateTransfer i} {hvalid : F.IsValidTransfer hw}
    (gc : GraphClosureDichotomyData F i hw hvalid)
    (c1 : Case1DiskResidueData F i gc.D) :
    c1.res_sEta = 0 ∧
    ((0 : F.V i), fun k => (c1.n k : ℂ)) ∈ gc.D ∧
    ((0 : A.gSpace), (0 : F.V i), fun k => (c1.n k : ℂ)) ∈ F.Ax i := by
  have hres0 : c1.res_sEta = 0 := lemma_3_1_zero_residue_general c1.toGeneralDiskZeroResidueData
  have hres_dF : c1.res_dF = (0, -(A.theta⁻¹ • (fun k => (c1.n k : ℂ)))) := by
    rw [c1.res_dF_eq, hres0, c1.res_exact_ab_eq_zero, c1.res_exact_tor_eq_zero,
      map_zero, sub_self, zero_sub]
  have hres_mem_D : c1.res_dF ∈ gc.D :=
    mem_of_dualAnnihilator_kill gc.D c1.res_dF c1.dual_annihilates_res
  have hn_mem_D : ((0 : F.V i), fun k => (c1.n k : ℂ)) ∈ gc.D := by
    rw [hres_dF] at hres_mem_D
    have hsm := gc.D.smul_mem (-A.theta) hres_mem_D
    have hsimp : (-A.theta) • ((0 : F.V i), -(A.theta⁻¹ • (fun k => (c1.n k : ℂ)))) =
        ((0 : F.V i), fun k => (c1.n k : ℂ)) := by
      ext
      · simp
      · simp [smul_neg, neg_smul, smul_smul, mul_inv_cancel₀ A.theta_ne_zero]
    rwa [hsimp] at hsm
  have hn_mem_Ax : ((0 : A.gSpace), (0 : F.V i), fun k => (c1.n k : ℂ)) ∈ F.Ax i := by
    apply gc.limit_mem_Ax
    intro q
    have hAd := derive_D_sub_AdAp F i gc q _ hn_mem_D
    exact mem_toric_of_mem_Ad_map (gc.uOf q) (gc.AdU q) (gc.AdU_restricts q) (gc.Ap q) _ hAd
  exact ⟨hres0, hn_mem_D, hn_mem_Ax⟩

/-- Compact-Albanese period containment and Case 2 elimination:
combining loop integrals, spanning of `V_{B,ℂ}`, `(D^⊥)^⊥ = D`, `derive_D_sub_AdAp`,
and `G`-invariance drives `{0} × V_{B,ℂ} × {0} ⊆ A_x`. -/
theorem lemma_3_2_compact_albanese_and_case2_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (i : F.Idx)
    {hw : F.CandidateTransfer i} {hvalid : F.IsValidTransfer hw}
    (gc : GraphClosureDichotomyData F i hw hvalid)
    (c2 : Case2AlbaneseLoopData F i gc.D) :
    (∀ γ, c2.int_dF γ = (-c2.loopHom γ, (0 : Fin (F.r i) → ℂ))) ∧
    (∀ v ∈ F.subvarHom c2.B, (v, (0 : Fin (F.r i) → ℂ)) ∈ gc.D) ∧
    (∀ v ∈ F.subvarHom c2.B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i) := by
  have hint : ∀ γ, c2.int_dF γ = (-c2.loopHom γ, (0 : Fin (F.r i) → ℂ)) := by
    intro γ
    rw [c2.int_dF_eq γ, c2.int_exact_ab_eq_zero γ, c2.int_exact_tor_eq_zero γ,
      c2.int_sEta_eq γ, LinearEquiv.symm_apply_apply, zero_sub]
  have hVB_D : ∀ v ∈ F.subvarHom c2.B, (v, (0 : Fin (F.r i) → ℂ)) ∈ gc.D := by
    intro v hv
    apply mem_of_dualAnnihilator_kill gc.D (v, (0 : Fin (F.r i) → ℂ))
    intro φ hφ
    rw [← c2.loopHom_span] at hv
    let ψ : F.V i →ₗ[ℂ] ℂ := φ.comp (LinearMap.inl ℂ (F.V i) (Fin (F.r i) → ℂ))
    have hrange_ker : Set.range c2.loopHom ⊆ (LinearMap.ker ψ : Set (F.V i)) := by
      rintro _ ⟨γ, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ψ, LinearMap.comp_apply, LinearMap.inl_apply]
      have hkill := c2.dual_annihilates_int γ φ hφ
      rw [hint γ] at hkill
      have hneg : (-c2.loopHom γ, (0 : Fin (F.r i) → ℂ)) =
          -((c2.loopHom γ, (0 : Fin (F.r i) → ℂ))) := by
        ext <;> simp
      rw [hneg, map_neg, neg_eq_zero] at hkill
      exact hkill
    have hspan_ker : Submodule.span ℂ (Set.range c2.loopHom) ≤ LinearMap.ker ψ :=
      Submodule.span_le.mpr hrange_ker
    exact hspan_ker hv
  have hVB_Ax : ∀ v ∈ F.subvarHom c2.B, ((0 : A.gSpace), v, (0 : Fin (F.r i) → ℂ)) ∈ F.Ax i := by
    intro v hv
    apply gc.limit_mem_Ax
    intro q
    exact sub_abelian_of_sub_Ad_map (gc.uOf q) (gc.AdU q) (gc.AdU_restricts q) (gc.Ap q)
      (F.subvarHom c2.B) (F.subvarHom_invariant c2.B)
      (fun u hu => derive_D_sub_AdAp F i gc q (u, 0) (hVB_D u hu))
      v hv
  exact ⟨hint, hVB_D, hVB_Ax⟩

end Lemmas31And32

section Theorem11AndCorollary12

/-- Split Semi-Abelian Schanuel (Independent-Rank Form):
strong induction on `dim X + r` combining the algebraic-endpoint base case, minimality
exclusions, valid Setting I transfer, raw `dF` inclusion, and the Zero-Residue / Compact-Albanese
dichotomy. -/
theorem theorem_1_1_proved
    {Qbar : IntermediateField ℚ ℂ} {A : FixedAbelianVariety Qbar}
    (F : SplitMotiveFamily A) (hyps : SchanuelExternalHyps F)
    (i : F.Idx) (hi : F.IndependentRank i) :
    Module.finrank ℂ (F.Ax i) = F.ambientDim i ∧
    (F.ambientDim i : Cardinal) ≤ Algebra.trdeg Qbar (F.fieldX i) := by
  have hrank : ∀ N : ℕ, ∀ j : F.Idx, F.IndependentRank j → F.dimX j + F.r j = N →
      Module.finrank ℂ (F.Ax j) = F.ambientDim j := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro j hj hN
      have hle : Module.finrank ℂ (F.Ax j) ≤ F.ambientDim j := by
        rw [← finrank_lieAmbient F j]
        exact Submodule.finrank_le (F.Ax j)
      by_contra hne
      have hstrict : Module.finrank ℂ (F.Ax j) < F.ambientDim j :=
        lt_of_le_of_ne hle hne
      by_cases halg : F.allEndpointsAlgebraic j
      · have hbase := (proposition_2_2_part2_proved F j hj
            (hyps.baseData j hj halg)
            (hyps.deligneSplitting j hj halg)
            (hyps.oaiMT j hj halg)
            (hyps.oaiOrbit j hj halg)).2
        exact hne hbase
      · have hmin : ∀ j', F.IndependentRank j' → F.dimX j' + F.r j' < F.dimX j + F.r j →
            Module.finrank ℂ (F.Ax j') = F.ambientDim j' :=
          fun j' hj' hlt => ih (F.dimX j' + F.r j') (hN ▸ hlt) j' hj' rfl
        obtain ⟨hw, hvalid⟩ := hyps.settingI.transfer j hj halg
        obtain ⟨gc⟩ := hyps.graphClosure j hj halg hw hvalid
        rcases gc.dichotomy with hc1 | hc2
        · obtain ⟨c1⟩ := hc1
          have hmem := (lemma_3_1_zero_residue_and_case1_proved F j gc c1).2.2
          exact lemma_2_3_part1_proved F hyps.quotients j hj hstrict hmin c1.n c1.n_ne_zero hmem
        · obtain ⟨c2⟩ := hc2
          have hsub := (lemma_3_2_compact_albanese_and_case2_proved F j gc c2).2.2
          exact lemma_2_3_part2_proved F hyps.quotients j hj hstrict hmin c2.B hsub
  have hdim : Module.finrank ℂ (F.Ax i) = F.ambientDim i := hrank (F.dimX i + F.r i) i hi rfl
  refine ⟨hdim, ?_⟩
  have htr := F.trdeg_ge_dimAx i
  rwa [hdim] at htr

/-- General-Tuple Split Semi-Abelian Schanuel:
derives reduced-field inclusion from quotient/monomial coordinate expressions via
`reduced_field_le_general_field`, applies Split Semi-Abelian Schanuel, and deduces the
simple-`A` multiplicity bound `dim MT(A) + 2 g m' + r'` from the annihilator rank formula
`simple_abelian_dim_eq_mul_rank`. -/
theorem corollary_1_2_proved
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
  have hsub : F.fieldX i_red ≤ F_gen := by
    rw [hfield_eq]
    exact reduced_field_le_general_field F_gen P_red y_red P0 ℓ_full φ_mat κ_φ θ log_full
      c_mat q_vec hP hy hP0 hℓ hκ hθ hlog
  have hthm := (theorem_1_1_proved F hyps i_red hi_red).2
  have hmono : Algebra.trdeg Qbar (F.fieldX i_red) ≤ Algebra.trdeg Qbar F_gen :=
    trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
  have hbound : ((A.dimG + 2 * F.dimX i_red + F.r i_red : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar F_gen := by
    simpa [SplitMotiveFamily.ambientDim] using hthm.trans hmono
  refine ⟨hbound, ?_⟩
  intro D _ mPts K_ann hdimX
  have hmul := (simple_abelian_dim_eq_mul_rank (D := D) A.g mPts K_ann).2
  have heq : A.dimG + 2 * F.dimX i_red + F.r i_red =
      A.dimG + 2 * A.g * Module.finrank D ((Fin mPts → D) ⧸ K_ann) + F.r i_red := by
    rw [hdimX, hmul]; ring
  rwa [← heq]

end Theorem11AndCorollary12

section Lemma41

/-- Wüstholz Analytic Subgroup Non-Torsion Criterion quantified over all nonzero homomorphisms
`φ : X → X'` (indexed by `HomIdx`, with `dφz φ ≠ 0`) and all positive integers `N ≥ 1`:
separates Wüstholz's Main Theorem (`WustholzSubgroupHyp`, supplying a positive-dimensional
algebraic subgroup inside the `1`-dimensional line `K · (1, N • dφ(z))`) from the geometric
obstruction (`NoNonconstantP1ToAbelianHyp`), deriving `Lie(H_0) = K · (1, N • dφ(z))` in
pure Mathlib via dimension equality `1 ≤ finrank ≤ 1`. -/
theorem lemma_4_1_wustholz_nontorsion_proved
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
  intro φ N hN hexp
  have hw_ne : (N : K) • dφz φ ≠ 0 :=
    smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hdφz_ne φ)
  obtain ⟨lieH0, hAlg, hdim_ge, hle⟩ := (hWus φ N hN).exists_pos_dim_subgroup hexp
  have hv_ne : ((1 : K), (N : K) • dφz φ) ≠ 0 := by
    intro h0
    exact one_ne_zero (congr_arg Prod.fst h0)
  have hspan_fin : Module.finrank K (Submodule.span K {((1 : K), (N : K) • dφz φ)}) = 1 :=
    finrank_span_singleton hv_ne
  have hdim_le : Module.finrank K lieH0 ≤ 1 := by
    rw [← hspan_fin]
    exact Submodule.finrank_mono hle
  have hfin_eq : Module.finrank K lieH0 =
      Module.finrank K (Submodule.span K {((1 : K), (N : K) • dφz φ)}) := by
    omega
  have hlie_eq : lieH0 = Submodule.span K {((1 : K), (N : K) • dφz φ)} :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  exact (hP1 φ N hN).no_nonzero_slope lieH0 hAlg hlie_eq hw_ne

end Lemma41

end SemiAbelianSchanuel
