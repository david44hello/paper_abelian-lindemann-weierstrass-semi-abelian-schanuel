/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SemiAbelianSchanuel.Defs.Inputs
public import SemiAbelianSchanuel.Proofs.AmbientAndBase
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Track B (Part 1): Pure-Mathlib Transcendence-Degree & Algebraic-Independence Engine

Pure-Mathlib transcendence-degree and algebraic-independence proofs for four-field additivity,
Abelian and Elliptic Lindemann--Weierstrass, logarithm independence, non-CM and CM elliptic
period independence, and linear change-of-basis preservation.
-/

namespace SemiAbelianSchanuel

open scoped Cardinal
open Algebra IntermediateField

section TranscendenceCore

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- `IntermediateField.adjoin K S` is algebraic over `Algebra.adjoin K S`
(every element is a quotient `a / b` with `a, b ∈ Algebra.adjoin K S`, `b ≠ 0`). -/
theorem isAlgebraic_adjoin_intermediateField (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (S : Set L) :
    letI : Algebra (Algebra.adjoin K S) (IntermediateField.adjoin K S) :=
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K S)).toRingHom.toAlgebra
    Algebra.IsAlgebraic (Algebra.adjoin K S) (IntermediateField.adjoin K S) := by
  let : Algebra (Algebra.adjoin K S) (IntermediateField.adjoin K S) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K S)).toRingHom.toAlgebra
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases hb0 : b = 0
  · subst hb0
    have : (⟨a / 0, hx⟩ : IntermediateField.adjoin K S) = 0 := Subtype.ext (by simp)
    rw [this]
    exact isAlgebraic_zero
  · let a' : Algebra.adjoin K S := ⟨a, ha⟩
    let b' : Algebra.adjoin K S := ⟨b, hb⟩
    refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
    · intro hp0
      have h1 := congrArg (fun p => Polynomial.coeff p 1) hp0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
      exact hb0 (congrArg Subtype.val h1)
    · apply Subtype.ext
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        ZeroMemClass.coe_zero]
      change b * (a / b) - a = 0
      rw [mul_div_cancel₀ a hb0, sub_self]

/-- Adjoining `S` as an intermediate field has the same transcendence degree as adjoining `S`
as a subalgebra. -/
theorem trdeg_intermediateField_adjoin_eq (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (S : Set L) :
    trdeg K (IntermediateField.adjoin K S) = trdeg K (Algebra.adjoin K S) := by
  let : Algebra (Algebra.adjoin K S) (IntermediateField.adjoin K S) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K S)).toRingHom.toAlgebra
  have : IsScalarTower K (Algebra.adjoin K S) (IntermediateField.adjoin K S) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (Algebra.adjoin K S) (IntermediateField.adjoin K S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b hab =>
      Subtype.ext (congrArg (fun z : IntermediateField.adjoin K S => (z : L)) hab)
  have : Algebra.IsAlgebraic (Algebra.adjoin K S) (IntermediateField.adjoin K S) :=
    isAlgebraic_adjoin_intermediateField K S
  have h := trdeg_add_eq K (Algebra.adjoin K S) (A := IntermediateField.adjoin K S)
  rw [trdeg_eq_zero (R := Algebra.adjoin K S) (A := IntermediateField.adjoin K S), add_zero] at h
  exact h.symm

/-- Transcendence degree of `IntermediateField.adjoin K S` is at most `#S`. -/
theorem trdeg_intermediateField_adjoin_le_card (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (S : Set L) :
    trdeg K (IntermediateField.adjoin K S) ≤ #S := by
  rw [trdeg_intermediateField_adjoin_eq]
  let S' : Set (Algebra.adjoin K S) := Subtype.val ⁻¹' S
  have htop : Algebra.adjoin K S' = ⊤ := by
    rw [_root_.eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmem : x ∈ (Algebra.adjoin K S').map (Algebra.adjoin K S).val := by
      rw [AlgHom.map_adjoin, Subalgebra.coe_val]
      have hsub : S ⊆ Subtype.val '' S' := by
        intro y hy
        exact ⟨⟨y, Algebra.subset_adjoin hy⟩, hy, rfl⟩
      exact Algebra.adjoin_mono hsub hx
    rcases hmem with ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← this]
  have : Algebra.IsAlgebraic (Algebra.adjoin K S') (Algebra.adjoin K S) := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ Algebra.adjoin K S' := htop ▸ trivial
    have : y = algebraMap (Algebra.adjoin K S') (Algebra.adjoin K S) ⟨y, hy⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk K S'
  refine hle.trans ?_
  let φ : S' → S := fun y => ⟨y.1.1, y.2⟩
  refine Cardinal.mk_le_of_injective (f := φ) fun a b h => ?_
  have hval : (a.1.1 : L) = (b.1.1 : L) := congrArg (fun z : S => (z : L)) h
  exact Subtype.ext (Subtype.ext hval)

/-- For a finite family `f : ι → L`, `trdeg K K(f) ≤ Fintype.card ι`. -/
theorem trdeg_intermediateField_adjoin_range_le_card {ι : Type*} [Fintype ι] (f : ι → L) :
    trdeg K (IntermediateField.adjoin K (Set.range f)) ≤ Fintype.card ι := by
  classical
  have h1 := trdeg_intermediateField_adjoin_le_card K (Set.range f)
  have hfin : (Set.range f).Finite := Set.finite_range f
  let : Fintype (Set.range f) := hfin.fintype
  have hcard : #(Set.range f) = (Fintype.card (Set.range f) : Cardinal) := Cardinal.mk_fintype _
  have hle_nat : Fintype.card (Set.range f) ≤ Fintype.card ι := by
    have htoFinset : hfin.toFinset = Finset.univ.image f := by
      ext x; simp
    calc Fintype.card (Set.range f) = hfin.toFinset.card := (Set.Finite.card_toFinset hfin).symm
      _ = (Finset.univ.image f).card := by rw [htoFinset]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card ι := rfl
  calc trdeg K (IntermediateField.adjoin K (Set.range f))
      ≤ #(Set.range f) := h1
    _ = (Fintype.card (Set.range f) : Cardinal) := hcard
    _ ≤ (Fintype.card ι : Cardinal) := Nat.cast_le.mpr hle_nat

/-- If a finite family `f : ι → L` generates an intermediate field of transcendence degree
at least `Fintype.card ι`, then `f` is algebraically independent over `K`. -/
theorem algebraicIndependent_of_card_le_trdeg_adjoin.{u, v, w}
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {ι : Type w} [Fintype ι] (f : ι → L)
    (hle : (Fintype.card ι : Cardinal.{v}) ≤
      trdeg K (IntermediateField.adjoin K (Set.range f))) :
    AlgebraicIndependent K f := by
  let E := IntermediateField.adjoin K (Set.range f)
  let fE : ι → E := fun i => ⟨f i, IntermediateField.subset_adjoin K (Set.range f) ⟨i, rfl⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fE)) E := by
    have hEq : (Algebra.adjoin K (Set.range fE)).map E.val =
        Algebra.adjoin K (Set.range f) := by
      rw [AlgHom.map_adjoin]
      congr 1
      ext x
      simp [fE]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    by_cases hb0 : b = 0
    · subst hb0
      have : (⟨a / 0, hx⟩ : E) = 0 := Subtype.ext (by simp)
      rw [this]
      exact isAlgebraic_zero
    · obtain ⟨aE, haE, haEq⟩ := hEq ▸ ha
      obtain ⟨bE, hbE, hbEq⟩ := hEq ▸ hb
      let a' : Algebra.adjoin K (Set.range fE) := ⟨aE, haE⟩
      let b' : Algebra.adjoin K (Set.range fE) := ⟨bE, hbE⟩
      refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
      · intro hp0
        have h1 := congrArg (fun p => Polynomial.coeff p 1) hp0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
        have hbE0 : bE = 0 := congrArg Subtype.val h1
        exact hb0 (by rw [← hbEq, hbE0, map_zero])
      · apply Subtype.ext
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          ZeroMemClass.coe_zero]
        have ha' : (aE : L) = a := haEq
        have hb' : (bE : L) = b := hbEq
        change (bE : L) * (a / b) - (aE : L) = 0
        rw [hb', ha', mul_div_cancel₀ a hb0, sub_self]
  have hle' : Cardinal.lift.{v, w} #ι ≤ Cardinal.lift.{w, v} (trdeg K E) := by
    rw [Cardinal.mk_fintype, Cardinal.lift_natCast]
    have h2 : Cardinal.lift.{w, v} (Fintype.card ι : Cardinal.{v}) ≤
        Cardinal.lift.{w, v} (trdeg K E) := Cardinal.lift_le.mpr hle
    simpa [Cardinal.lift_natCast] using h2
  have htb : IsTranscendenceBasis K fE :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K fE hle'
  exact htb.1.map' (f := E.val) Subtype.val_injective

/-- An algebraically independent finite family `f : ι → L` generates an intermediate field
of transcendence degree `Fintype.card ι`. -/
theorem trdeg_intermediateField_adjoin_range_eq_card.{u, v, w}
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {ι : Type w} [Fintype ι] {f : ι → L}
    (hf : AlgebraicIndependent K f) :
    trdeg K (IntermediateField.adjoin K (Set.range f)) = Fintype.card ι := by
  apply le_antisymm (trdeg_intermediateField_adjoin_range_le_card f)
  let E := IntermediateField.adjoin K (Set.range f)
  let fE : ι → E := fun i => ⟨f i, IntermediateField.subset_adjoin K (Set.range f) ⟨i, rfl⟩⟩
  have hfE : AlgebraicIndependent K fE := by
    refine (algebraicIndependent_iff_injective_aeval).mpr ?_
    intro p q hpq
    apply hf
    have hcomp : E.val.comp (MvPolynomial.aeval fE) = MvPolynomial.aeval f :=
      MvPolynomial.algHom_ext fun i => by simp [fE]
    calc MvPolynomial.aeval f p = E.val (MvPolynomial.aeval fE p) := by
          rw [← AlgHom.comp_apply, hcomp]
      _ = E.val (MvPolynomial.aeval fE q) := congrArg E.val hpq
      _ = MvPolynomial.aeval f q := by rw [← AlgHom.comp_apply, hcomp]
  have hle : Cardinal.lift.{v, w} #ι ≤ Cardinal.lift.{w, v} (trdeg K E) :=
    hfE.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at hle
  have hle2 : Cardinal.lift.{w, v} (Fintype.card ι : Cardinal.{v}) ≤
      Cardinal.lift.{w, v} (trdeg K E) := by
    simpa [Cardinal.lift_natCast] using hle
  exact Cardinal.lift_le.mp hle2

/-- Canonical `E₁`-algebra isomorphism between `IntermediateField.extendScalars hle` and `E₂`. -/
private def extendScalarsEquiv {E₁ E₂ : IntermediateField K L} (hle : E₁ ≤ E₂) :
    letI : Algebra E₁ E₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    ↥(IntermediateField.extendScalars hle) ≃ₐ[E₁] ↥E₂ :=
  letI : Algebra E₁ E₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

/-- Two-field subadditivity of transcendence degree:
`trdeg K (E₁ ⊔ E₂) ≤ trdeg K E₁ + trdeg K E₂`. -/
theorem trdeg_sup_le_add (E₁ E₂ : IntermediateField K L) :
    trdeg K ↥(E₁ ⊔ E₂) ≤ trdeg K E₁ + trdeg K E₂ := by
  let : Algebra E₁ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have : IsScalarTower K E₁ ↥(E₁ ⊔ E₂) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← trdeg_add_eq K E₁ (A := ↥(E₁ ⊔ E₂))]
  gcongr
  obtain ⟨s₂, hs₂⟩ := exists_isTranscendenceBasis K E₂
  let j : E₂ →ₐ[K] ↥(E₁ ⊔ E₂) := IntermediateField.inclusion le_sup_right
  let M : IntermediateField E₁ ↥(E₁ ⊔ E₂) := IntermediateField.adjoin E₁ (j '' s₂)
  have : Algebra.IsAlgebraic M ↥(E₁ ⊔ E₂) := by
    let S_alg : IntermediateField K L :=
      { carrier := {x : L | ∃ hx : x ∈ E₁ ⊔ E₂, IsAlgebraic M (⟨x, hx⟩ : ↥(E₁ ⊔ E₂))}
        zero_mem' := ⟨zero_mem _, isAlgebraic_zero⟩
        one_mem' := ⟨one_mem _, isAlgebraic_one⟩
        add_mem' := by
          rintro a b ⟨ha, halg⟩ ⟨hb, hblg⟩
          exact ⟨add_mem ha hb, halg.add hblg⟩
        mul_mem' := by
          rintro a b ⟨ha, halg⟩ ⟨hb, hblg⟩
          exact ⟨mul_mem ha hb, halg.mul hblg⟩
        inv_mem' := by
          rintro a ⟨ha, halg⟩
          exact ⟨inv_mem ha, halg.inv⟩
        algebraMap_mem' := fun c => by
          refine ⟨IntermediateField.algebraMap_mem _ c, ?_⟩
          have : (⟨algebraMap K L c, IntermediateField.algebraMap_mem (E₁ ⊔ E₂) c⟩ : ↥(E₁ ⊔ E₂)) =
              algebraMap M ↥(E₁ ⊔ E₂) (algebraMap E₁ M (algebraMap K E₁ c)) :=
            Subtype.ext rfl
          rw [this]
          exact isAlgebraic_algebraMap _ }
    have hE1 : E₁ ≤ S_alg := by
      intro x hx
      refine ⟨(le_sup_left : E₁ ≤ E₁ ⊔ E₂) hx, ?_⟩
      have : (⟨x, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) hx⟩ : ↥(E₁ ⊔ E₂)) =
          algebraMap M ↥(E₁ ⊔ E₂) (algebraMap E₁ M ⟨x, hx⟩) :=
        Subtype.ext rfl
      rw [this]
      exact isAlgebraic_algebraMap _
    have hE2 : E₂ ≤ S_alg := by
      intro x hx
      refine ⟨(le_sup_right : E₂ ≤ E₁ ⊔ E₂) hx, ?_⟩
      have halg_x : IsAlgebraic (Algebra.adjoin K s₂) (⟨x, hx⟩ : E₂) := by
        have h := hs₂.isAlgebraic.isAlgebraic ⟨x, hx⟩
        rwa [Subtype.range_coe] at h
      obtain ⟨p, hp0, hpx⟩ := halg_x
      let φ : Algebra.adjoin K s₂ →ₐ[K] M :=
        { toFun := fun y =>
            ⟨j y.1, by
              have hy : y.1 ∈ Algebra.adjoin K s₂ := y.2
              have hmem : j y.1 ∈ (Algebra.adjoin K s₂).map j := ⟨y.1, hy, rfl⟩
              rw [AlgHom.map_adjoin] at hmem
              have hsub : Algebra.adjoin K (j '' s₂) ≤ M.toSubalgebra.restrictScalars K := by
                rw [Algebra.adjoin_le_iff]
                intro z hz
                exact IntermediateField.subset_adjoin E₁ (j '' s₂) hz
              exact hsub hmem⟩
          map_one' := Subtype.ext (map_one j)
          map_mul' := fun a b => Subtype.ext (map_mul j a.1 b.1)
          map_zero' := Subtype.ext (map_zero j)
          map_add' := fun a b => Subtype.ext (map_add j a.1 b.1)
          commutes' := fun c => Subtype.ext (j.commutes c) }
      refine ⟨p.map φ.toRingHom, ?_, ?_⟩
      · intro hpz
        apply hp0
        have hinj : Function.Injective φ := by
          intro a b hab
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : M => (z.1.1 : L)) hab
        exact Polynomial.map_injective φ.toRingHom hinj (by simpa using hpz)
      · have hcomp : (algebraMap M ↥(E₁ ⊔ E₂)).comp φ.toRingHom =
            j.toRingHom.comp (Algebra.adjoin K s₂).val.toRingHom := by
          ext ⟨y, hy⟩
          rfl
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
        change Polynomial.eval₂ (j.toRingHom.comp (algebraMap (Algebra.adjoin K s₂) E₂))
          (j.toRingHom ⟨x, hx⟩) p = 0
        rw [← Polynomial.hom_eval₂]
        simpa [Polynomial.aeval_def] using congrArg j hpx
    have hsup : E₁ ⊔ E₂ ≤ S_alg := sup_le hE1 hE2
    refine ⟨fun x => ?_⟩
    obtain ⟨_, halg⟩ := hsup x.2
    exact halg
  have htower := trdeg_add_eq E₁ M (A := ↥(E₁ ⊔ E₂))
  rw [trdeg_eq_zero (R := M) (A := ↥(E₁ ⊔ E₂)), add_zero] at htower
  rw [← htower]
  calc trdeg E₁ M
      ≤ #(j '' s₂) := trdeg_intermediateField_adjoin_le_card E₁ (j '' s₂)
    _ ≤ #s₂ := Cardinal.mk_image_le
    _ = trdeg K E₂ := hs₂.cardinalMk_eq_trdeg

/-- Finite-family subadditivity of transcendence degree. -/
theorem trdeg_iSup_le_sum {ι : Type*} (S : Finset ι) (E : ι → IntermediateField K L) :
    trdeg K ↥(⨆ i ∈ S, E i) ≤ ∑ i ∈ S, trdeg K (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), E i) = ⊥ := by simp
    have : Algebra.IsAlgebraic K ↥(⨆ i ∈ (∅ : Finset ι), E i) := by
      rw [hbot]
      exact Algebra.IsAlgebraic.of_finite K (⊥ : IntermediateField K L)
    simp [trdeg_eq_zero]
  | @insert a s ha ih =>
    have hEq : (⨆ i ∈ insert a s, E i) = E a ⊔ ⨆ i ∈ s, E i := by
      apply le_antisymm
      · refine iSup₂_le fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂ (f := fun j _ => E j) i his)
      · exact sup_le (le_iSup₂ (f := fun j _ => E j) a (Finset.mem_insert_self a s))
          (iSup₂_le fun i hi => le_iSup₂ (f := fun j _ => E j) i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    have h1 : trdeg K ↥(⨆ i ∈ insert a s, E i) =
        trdeg K ↥(E a ⊔ ⨆ i ∈ s, E i) :=
      (IntermediateField.equivOfEq hEq).trdeg_eq
    rw [h1]
    exact (trdeg_sup_le_add (E a) (⨆ i ∈ s, E i)).trans (add_le_add_right ih _)

/-- Master finite-family exact additivity theorem. -/
theorem fin_family_additivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → IntermediateField K L) (d : ι → ℕ)
    (hub : ∀ i, trdeg K (E i) ≤ d i)
    (hlow : ((∑ i, d i : ℕ) : Cardinal) ≤ trdeg K ↥(⨆ i, E i)) :
    (∀ S : Finset ι, trdeg K ↥(⨆ i ∈ S, E i) = ((∑ i ∈ S, d i : ℕ) : Cardinal)) ∧
    (∀ i : ι, trdeg K (E i) = (d i : Cardinal)) := by
  have hS_ub : ∀ S : Finset ι,
      trdeg K ↥(⨆ i ∈ S, E i) ≤ ((∑ i ∈ S, d i : ℕ) : Cardinal) := by
    intro S
    calc trdeg K ↥(⨆ i ∈ S, E i)
        ≤ ∑ i ∈ S, trdeg K (E i) := trdeg_iSup_le_sum S E
      _ ≤ ∑ i ∈ S, (d i : Cardinal) := Finset.sum_le_sum fun i _ => hub i
      _ = ((∑ i ∈ S, d i : ℕ) : Cardinal) := by simp
  have hS_eq : ∀ S : Finset ι,
      trdeg K ↥(⨆ i ∈ S, E i) = ((∑ i ∈ S, d i : ℕ) : Cardinal) := by
    intro S
    let Sc := Finset.univ \ S
    have hjoin : (⨆ i ∈ S, E i) ⊔ (⨆ i ∈ Sc, E i) = ⨆ i, E i := by
      apply le_antisymm
      · refine sup_le (iSup₂_le fun i _ => le_iSup E i) (iSup₂_le fun i _ => le_iSup E i)
      · refine iSup_le fun i => ?_
        by_cases hi : i ∈ S
        · exact le_sup_of_le_left (le_iSup₂ (f := fun j _ => E j) i hi)
        · exact le_sup_of_le_right
            (le_iSup₂ (f := fun j _ => E j) i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))
    have hsum_nat : ∑ i ∈ S, d i + ∑ i ∈ Sc, d i = ∑ i, d i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext i
      simp
    have hle1 := hS_ub S
    have hle2 := hS_ub Sc
    have htot : ((∑ i, d i : ℕ) : Cardinal) ≤
        trdeg K ↥(⨆ i ∈ S, E i) + trdeg K ↥(⨆ i ∈ Sc, E i) := by
      calc ((∑ i, d i : ℕ) : Cardinal)
          ≤ trdeg K ↥(⨆ i, E i) := hlow
        _ = trdeg K ↥((⨆ i ∈ S, E i) ⊔ (⨆ i ∈ Sc, E i)) :=
            (IntermediateField.equivOfEq hjoin.symm).trdeg_eq
        _ ≤ trdeg K ↥(⨆ i ∈ S, E i) + trdeg K ↥(⨆ i ∈ Sc, E i) :=
            trdeg_sup_le_add _ _
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (hle1.trans_lt Cardinal.natCast_lt_aleph0)
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp (hle2.trans_lt Cardinal.natCast_lt_aleph0)
    rw [ha] at hle1 htot ⊢
    rw [hb] at hle2 htot
    norm_cast at hle1 hle2 htot ⊢
    omega
  refine ⟨hS_eq, fun i => ?_⟩
  have hsingle : (⨆ j ∈ ({i} : Finset ι), E j) = E i := by simp
  have := hS_eq {i}
  rw [(IntermediateField.equivOfEq hsingle).trdeg_eq] at this
  simpa using this

/-- Mutual algebraic-closure invariance of transcendence degree. -/
theorem trdeg_eq_of_mutually_isAlgebraic
    (F₁ F₂ : IntermediateField K L)
    (h12 : ∀ x ∈ F₂, IsAlgebraic F₁ x)
    (h21 : ∀ x ∈ F₁, IsAlgebraic F₂ x) :
    trdeg K F₁ = trdeg K F₂ := by
  have helper : ∀ A B : IntermediateField K L, (∀ x ∈ B, IsAlgebraic A x) →
      trdeg K A = trdeg K ↥(A ⊔ B) := by
    intro A B hAB
    let : Algebra A ↥(A ⊔ B) := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
    have : IsScalarTower K A ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic A ↥(A ⊔ B) := by
      let S : IntermediateField K L :=
        { carrier := {x : L | IsAlgebraic A x}
          zero_mem' := isAlgebraic_zero
          one_mem' := isAlgebraic_one
          add_mem' := fun {a b} ha hb => ha.add hb
          mul_mem' := fun {a b} ha hb => ha.mul hb
          inv_mem' := fun {a} ha => ha.inv
          algebraMap_mem' := fun c => by
            have : algebraMap K L c = algebraMap A L (algebraMap K A c) := rfl
            rw [this]
            exact isAlgebraic_algebraMap _ }
      have hle : A ⊔ B ≤ S := sup_le (fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : A)) hAB
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨p, hp0, hpx⟩ := hle hx
      refine ⟨p, hp0, Subtype.ext ?_⟩
      have heval : ((Polynomial.aeval (⟨x, hx⟩ : ↥(A ⊔ B)) p : ↥(A ⊔ B)) : L) =
          Polynomial.aeval x p := by
        have hcomp : (IntermediateField.val (A ⊔ B)).toRingHom.comp (algebraMap A ↥(A ⊔ B)) =
            algebraMap A L := rfl
        rw [Polynomial.aeval_def, Polynomial.aeval_def, ← hcomp]
        exact Polynomial.hom_eval₂ p (algebraMap A ↥(A ⊔ B))
          (IntermediateField.val (A ⊔ B)).toRingHom (⟨x, hx⟩ : ↥(A ⊔ B))
      rw [heval, hpx]
      rfl
    have h := trdeg_add_eq K A (A := ↥(A ⊔ B))
    rw [trdeg_eq_zero (R := A) (A := ↥(A ⊔ B)), add_zero] at h
    exact h
  calc trdeg K F₁
      = trdeg K ↥(F₁ ⊔ F₂) := helper F₁ F₂ h12
    _ = trdeg K ↥(F₂ ⊔ F₁) := (IntermediateField.equivOfEq (sup_comm F₁ F₂)).trdeg_eq
    _ = trdeg K F₂ := (helper F₂ F₁ h21).symm

/-- Transitivity of `IsAlgebraic` across intermediate fields `A ≤ B` in `L / K`
(via `trdeg_add_eq` + `trdeg_eq_zero_iff`). -/
private lemma isAlgebraic_of_tower_le {A B : IntermediateField K L}
    (hAB : ∀ y ∈ B, IsAlgebraic A y) {z : L} (hz : IsAlgebraic B z) :
    IsAlgebraic A z := by
  let M := A ⊔ B
  let : Algebra A M := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have : IsScalarTower K A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAM_alg : Algebra.IsAlgebraic A M := by
    let S : IntermediateField K L :=
      { carrier := {x : L | IsAlgebraic A x}
        zero_mem' := isAlgebraic_zero
        one_mem' := isAlgebraic_one
        add_mem' := fun {a b} ha hb => ha.add hb
        mul_mem' := fun {a b} ha hb => ha.mul hb
        inv_mem' := fun {a} ha => ha.inv
        algebraMap_mem' := fun c => by
          have : algebraMap K L c = algebraMap A L (algebraMap K A c) := rfl
          rw [this]
          exact isAlgebraic_algebraMap _ }
    have hle : M ≤ S := sup_le (fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : A)) hAB
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := hle hx
    refine ⟨p, hp0, Subtype.ext ?_⟩
    have hcomp : (IntermediateField.val M).toRingHom.comp (algebraMap A M) = algebraMap A L := rfl
    have heval : ((Polynomial.aeval (⟨x, hx⟩ : M) p : M) : L) = Polynomial.aeval x p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, ← hcomp]
      exact Polynomial.hom_eval₂ p (algebraMap A M) (IntermediateField.val M).toRingHom ⟨x, hx⟩
    rw [heval, hpx]
    rfl
  have hzM : IsAlgebraic M z := by
    obtain ⟨p, hp0, hpz⟩ := hz
    let incl : B →ₐ[K] M := IntermediateField.inclusion le_sup_right
    refine ⟨p.map incl.toRingHom, ?_, ?_⟩
    · intro h0
      apply hp0
      have hinj : Function.Injective incl.toRingHom := fun a b hab =>
        Subtype.ext (congrArg (fun u : M => (u : L)) hab)
      exact Polynomial.map_injective incl.toRingHom hinj (by simpa using h0)
    · have hcomp : (algebraMap M L).comp incl.toRingHom = algebraMap B L := by ext u; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hpz
  let Mz : IntermediateField M L := IntermediateField.adjoin M {z}
  have hMz_alg : Algebra.IsAlgebraic M Mz := by
    let S : IntermediateField M L :=
      { carrier := {x : L | IsAlgebraic M x}
        zero_mem' := isAlgebraic_zero
        one_mem' := isAlgebraic_one
        add_mem' := fun {a b} ha hb => ha.add hb
        mul_mem' := fun {a b} ha hb => ha.mul hb
        inv_mem' := fun {a} ha => ha.inv
        algebraMap_mem' := fun c => isAlgebraic_algebraMap c }
    have hle : Mz ≤ S := IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hzM)
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := hle hx
    refine ⟨p, hp0, Subtype.ext ?_⟩
    have hcomp : (IntermediateField.val Mz).toRingHom.comp (algebraMap M Mz) =
        algebraMap M L := rfl
    have heval : ((Polynomial.aeval (⟨x, hx⟩ : Mz) p : Mz) : L) = Polynomial.aeval x p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, ← hcomp]
      exact Polynomial.hom_eval₂ p (algebraMap M Mz) (IntermediateField.val Mz).toRingHom ⟨x, hx⟩
    rw [heval, hpx]
    rfl
  let : Algebra A Mz := ((IntermediateField.val Mz).toRingHom.comp (algebraMap M Mz) |> fun _ =>
    ((algebraMap M Mz).comp (algebraMap A M)).toAlgebra)
  have : IsScalarTower A M Mz := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hadd := trdeg_add_eq A M (A := Mz)
  rw [trdeg_eq_zero (R := A) (A := M), trdeg_eq_zero (R := M) (A := Mz), add_zero] at hadd
  have hAMz : Algebra.IsAlgebraic A Mz := (trdeg_eq_zero_iff (R := A) (A := Mz)).mp hadd.symm
  obtain ⟨p, hp0, hpz⟩ := hAMz.isAlgebraic ⟨z, IntermediateField.subset_adjoin M {z} rfl⟩
  refine ⟨p, hp0, ?_⟩
  have hcomp : (IntermediateField.val Mz).toRingHom.comp (algebraMap A Mz) = algebraMap A L := rfl
  have h1 := congrArg (IntermediateField.val Mz) hpz
  rw [Polynomial.aeval_def, ← hcomp]
  change Polynomial.eval₂ ((IntermediateField.val Mz).toRingHom.comp (algebraMap A Mz))
    ((IntermediateField.val Mz).toRingHom ⟨z, IntermediateField.subset_adjoin M {z} rfl⟩) p = 0
  rw [← Polynomial.hom_eval₂]
  simpa [Polynomial.aeval_def] using h1

/-- Restricting scalars of `AlgebraicIndependent` along an inclusion `K ≤ E` of intermediate
fields inside `L`. -/
private lemma algebraicIndependent_restrict_base {E : IntermediateField K L}
    {ι : Type*} {f : ι → L} (hf : AlgebraicIndependent E f) :
    AlgebraicIndependent K f := by
  refine (algebraicIndependent_iff_injective_aeval).mpr ?_
  intro p q hpq
  have hinj : Function.Injective (algebraMap K E) := (algebraMap K E).injective
  have hmap : MvPolynomial.aeval f (MvPolynomial.map (algebraMap K E) p) =
      MvPolynomial.aeval f (MvPolynomial.map (algebraMap K E) q) := by
    have h1 : ∀ r : MvPolynomial ι K,
        MvPolynomial.aeval f (MvPolynomial.map (algebraMap K E) r) = MvPolynomial.aeval f r := by
      intro r
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rfl
    rw [h1 p, h1 q, hpq]
  exact MvPolynomial.map_injective (algebraMap K E) hinj (hf hmap)

/-- Restricting scalars of `AlgebraicIndependent` along `E₁ ≤ E₂` of intermediate fields. -/
private lemma algebraicIndependent_restrict_intermediate {E₁ E₂ : IntermediateField K L}
    (hle : E₁ ≤ E₂) {ι : Type*} {f : ι → L} (hf : AlgebraicIndependent E₂ f) :
    AlgebraicIndependent E₁ f := by
  let : Algebra E₁ E₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  refine (algebraicIndependent_iff_injective_aeval).mpr ?_
  intro p q hpq
  have hinj : Function.Injective (algebraMap E₁ E₂) := (algebraMap E₁ E₂).injective
  have hmap : MvPolynomial.aeval f (MvPolynomial.map (algebraMap E₁ E₂) p) =
      MvPolynomial.aeval f (MvPolynomial.map (algebraMap E₁ E₂) q) := by
    have h1 : ∀ r : MvPolynomial ι E₁,
        MvPolynomial.aeval f (MvPolynomial.map (algebraMap E₁ E₂) r) = MvPolynomial.aeval f r := by
      intro r
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rfl
    rw [h1 p, h1 q, hpq]
  exact MvPolynomial.map_injective (algebraMap E₁ E₂) hinj (hf hmap)

/-- Tower-law algebraic independence over a base intermediate field `K_P`. -/
theorem algebraicIndependent_over_intermediateField_of_trdeg
    {ι : Type*} [Fintype ι] (K_P : IntermediateField K L) (d_G : ℕ)
    (hKP : trdeg K K_P = d_G) (f : ι → L)
    (hlow : ((d_G + Fintype.card ι : ℕ) : Cardinal) ≤
      trdeg K ↥(K_P ⊔ IntermediateField.adjoin K (Set.range f))) :
    AlgebraicIndependent K_P f := by
  let E_rel : IntermediateField K_P L := IntermediateField.adjoin K_P (Set.range f)
  have hEq : E_rel.restrictScalars K = K_P ⊔ IntermediateField.adjoin K (Set.range f) :=
    IntermediateField.restrictScalars_adjoin_eq_sup (F := K) K_P (Set.range f)
  have htr : trdeg K E_rel = trdeg K ↥(K_P ⊔ IntermediateField.adjoin K (Set.range f)) :=
    (IntermediateField.equivOfEq hEq).trdeg_eq
  have hadd := trdeg_add_eq K K_P (A := E_rel)
  rw [hKP, htr] at hadd
  have hle_rel : (Fintype.card ι : Cardinal) ≤ trdeg K_P E_rel := by
    have hub : trdeg K_P E_rel ≤ Fintype.card ι :=
      trdeg_intermediateField_adjoin_range_le_card (K := K_P) f
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hub.trans_lt Cardinal.natCast_lt_aleph0)
    rw [hm] at hadd ⊢
    have hlow' : ((d_G + Fintype.card ι : ℕ) : Cardinal) ≤ (d_G : Cardinal) + (m : Cardinal) :=
      hlow.trans_eq hadd.symm
    norm_cast at hlow' ⊢
    omega
  exact algebraicIndependent_of_card_le_trdeg_adjoin (K := K_P) f hle_rel

/-- Tower joining of algebraically independent finite families. -/
theorem algebraicIndependent_sumElim_of_over_adjoin
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {u : ι₁ → L} {v : ι₂ → L}
    (hu : AlgebraicIndependent K u)
    (hv : AlgebraicIndependent (IntermediateField.adjoin K (Set.range u)) v) :
    AlgebraicIndependent K (Sum.elim u v) := by
  let Ku := IntermediateField.adjoin K (Set.range u)
  let E_rel : IntermediateField Ku L := IntermediateField.adjoin Ku (Set.range v)
  have hEq : E_rel.restrictScalars K = IntermediateField.adjoin K (Set.range (Sum.elim u v)) := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup (F := K), ← IntermediateField.adjoin_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have h1 : trdeg K Ku = Fintype.card ι₁ :=
    trdeg_intermediateField_adjoin_range_eq_card hu
  have h2 : trdeg Ku E_rel = Fintype.card ι₂ :=
    trdeg_intermediateField_adjoin_range_eq_card (K := Ku) hv
  have hadd := trdeg_add_eq K Ku (A := E_rel)
  rw [h1, h2] at hadd
  have htr : trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim u v))) =
      ((Fintype.card (ι₁ ⊕ ι₂) : ℕ) : Cardinal) := by
    have htr1 : trdeg K E_rel = trdeg K ↥(E_rel.restrictScalars K) := rfl
    rw [← (IntermediateField.equivOfEq hEq).trdeg_eq, ← htr1, ← hadd]
    simp [Fintype.card_sum]
  exact algebraicIndependent_of_card_le_trdeg_adjoin (Sum.elim u v) htr.ge

/-- Elliptic non-CM (`b = 2`) Legendre `2πi` independence. -/
theorem elliptic_nonCM_period_indep {ω₁ ω₂ η₁ η₂ θ : L}
    (h : AlgebraicIndependent K ![ω₁, ω₂, η₁, η₂])
    (hleg : θ = ω₂ * η₁ - ω₁ * η₂) :
    AlgebraicIndependent K ![ω₁, ω₂, θ] := by
  have hω1 : ω₁ ≠ 0 := by
    have := h.ne_zero (0 : Fin 4)
    simpa using this
  have hEq : IntermediateField.adjoin K (Set.range ![ω₁, ω₂, η₁, θ]) =
      IntermediateField.adjoin K (Set.range ![ω₁, ω₂, η₁, η₂]) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
      · simp only [hleg]
        exact sub_mem (mul_mem (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩))
          (mul_mem (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩))
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩
      · have hη2 : η₂ = (ω₂ * η₁ - θ) / ω₁ := by
          rw [hleg]
          field_simp [hω1]
          ring
        simp only [hη2]
        exact div_mem (sub_mem (mul_mem (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩))
          (IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩))
          (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)
  have htr : trdeg K (IntermediateField.adjoin K (Set.range ![ω₁, ω₂, η₁, θ])) =
      (Fintype.card (Fin 4) : Cardinal) := by
    rw [(IntermediateField.equivOfEq hEq).trdeg_eq]
    exact trdeg_intermediateField_adjoin_range_eq_card h
  have h4 : AlgebraicIndependent K ![ω₁, ω₂, η₁, θ] :=
    algebraicIndependent_of_card_le_trdeg_adjoin ![ω₁, ω₂, η₁, θ] htr.ge
  let emb : Fin 3 → Fin 4 := ![0, 1, 3]
  have hemb : Function.Injective emb := by decide
  have hcomp : ![ω₁, ω₂, θ] = ![ω₁, ω₂, η₁, θ] ∘ emb := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  exact h4.comp emb hemb

/-- Elliptic CM (`b = 1`) Legendre `2πi` independence. -/
theorem elliptic_CM_period_indep {ω₁ η₁ θ : L} {c₁ c₂ : K}
    (h : AlgebraicIndependent K ![ω₁, η₁])
    (hc₁ : c₁ ≠ 0)
    (hleg : θ = algebraMap K L c₁ * ω₁ * η₁ - algebraMap K L c₂ * ω₁ ^ 2) :
    AlgebraicIndependent K ![ω₁, θ] := by
  have hω1 : ω₁ ≠ 0 := by
    have := h.ne_zero (0 : Fin 2)
    simpa using this
  have hc1L : algebraMap K L c₁ ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc₁
  have hEq : IntermediateField.adjoin K (Set.range ![ω₁, θ]) =
      IntermediateField.adjoin K (Set.range ![ω₁, η₁]) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      · simp only [hleg]
        have h0 : ω₁ ∈ IntermediateField.adjoin K (Set.range ![ω₁, η₁]) :=
          IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
        have h1 : η₁ ∈ IntermediateField.adjoin K (Set.range ![ω₁, η₁]) :=
          IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
        exact sub_mem (mul_mem (mul_mem (IntermediateField.algebraMap_mem _ c₁) h0) h1)
          (mul_mem (IntermediateField.algebraMap_mem _ c₂) (pow_mem h0 2))
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
      · have hη1 : η₁ = (θ + algebraMap K L c₂ * ω₁ ^ 2) / (algebraMap K L c₁ * ω₁) := by
          rw [hleg]
          field_simp [hc1L, hω1]
          ring
        simp only [hη1]
        have h0 : ω₁ ∈ IntermediateField.adjoin K (Set.range ![ω₁, θ]) :=
          IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
        have h1 : θ ∈ IntermediateField.adjoin K (Set.range ![ω₁, θ]) :=
          IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
        exact div_mem (add_mem h1 (mul_mem (IntermediateField.algebraMap_mem _ c₂) (pow_mem h0 2)))
          (mul_mem (IntermediateField.algebraMap_mem _ c₁) h0)
  have htr : trdeg K (IntermediateField.adjoin K (Set.range ![ω₁, θ])) =
      (Fintype.card (Fin 2) : Cardinal) := by
    rw [(IntermediateField.equivOfEq hEq).trdeg_eq]
    exact trdeg_intermediateField_adjoin_range_eq_card h
  exact algebraicIndependent_of_card_le_trdeg_adjoin ![ω₁, θ] htr.ge

/-- Linear change-of-basis preservation of algebraic independence. -/
theorem algebraicIndependent_of_linearIndependent_in_span
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {e : ι → L} {w : κ → L}
    (he : AlgebraicIndependent K e)
    (hw_lin : LinearIndependent K w)
    (hw_span : ∀ j, w j ∈ Submodule.span K (Set.range e)) :
    AlgebraicIndependent K w := by
  classical
  let V : Submodule K L := Submodule.span K (Set.range e)
  have he_lin : LinearIndependent K e := he.linearIndependent
  let b_e : Module.Basis ι K V := Module.Basis.span he_lin
  let wV : κ → V := fun j => ⟨w j, hw_span j⟩
  have hwV_lin : LinearIndependent K wV := hw_lin.of_comp V.subtype
  have hwV_on : LinearIndepOn K id (Set.range wV) := hwV_lin.linearIndepOn_id
  let b_ext := Module.Basis.extend hwV_on
  have hs_sub : Set.range wV ⊆ hwV_on.extend (Set.subset_univ _) :=
    hwV_on.subset_extend (Set.subset_univ _)
  have : Module.Finite K V := Module.Finite.of_basis b_e
  have hfin_set : (hwV_on.extend (Set.subset_univ _)).Finite :=
    b_ext.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K V)
  let : Fintype ↥(hwV_on.extend (Set.subset_univ _)) := hfin_set.fintype
  let w_full : ↥(hwV_on.extend (Set.subset_univ _)) → L := fun x => (x.1 : L)
  have hEq : IntermediateField.adjoin K (Set.range w_full) =
      IntermediateField.adjoin K (Set.range e) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨⟨v, _⟩, rfl⟩
      change (v : L) ∈ IntermediateField.adjoin K (Set.range e)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ v.2
      · rintro y ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin K (Set.range e) ⟨i, rfl⟩
      · exact zero_mem _
      · intro a b _ _ ha hb; exact add_mem ha hb
      · intro c a _ ha
        rw [Algebra.smul_def]
        exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
    · rw [IntermediateField.adjoin_le_iff]
      rintro x ⟨i, rfl⟩
      have hiV : (⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) ∈
          Submodule.span K (Set.range b_ext) := by
        rw [b_ext.span_eq]; trivial
      have hiL : e i ∈ Submodule.span K (Set.range w_full) := by
        have hmap := Submodule.mem_map_of_mem (f := V.subtype) hiV
        rw [Submodule.map_span] at hmap
        have hrange : V.subtype '' Set.range b_ext = Set.range w_full := by
          ext y
          simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, w_full, b_ext,
            Module.Basis.coe_extend]
          constructor
          · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
          · rintro ⟨z, rfl⟩; exact ⟨z.1, ⟨z, rfl⟩, rfl⟩
        rw [hrange] at hmap
        exact hmap
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hiL
      · rintro y ⟨z, rfl⟩
        exact IntermediateField.subset_adjoin K (Set.range w_full) ⟨z, rfl⟩
      · exact zero_mem _
      · intro a b _ _ ha hb; exact add_mem ha hb
      · intro c a _ ha
        rw [Algebra.smul_def]
        exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
  have hcard : Fintype.card ↥(hwV_on.extend (Set.subset_univ _)) = Fintype.card ι := by
    have h1 := Module.finrank_eq_card_basis b_e
    have h2 := Module.finrank_eq_card_basis b_ext
    omega
  have htr : trdeg K (IntermediateField.adjoin K (Set.range w_full)) =
      (Fintype.card ↥(hwV_on.extend (Set.subset_univ _)) : Cardinal) := by
    rw [(IntermediateField.equivOfEq hEq).trdeg_eq,
      trdeg_intermediateField_adjoin_range_eq_card he, hcard]
  have hw_full_alg : AlgebraicIndependent K w_full :=
    algebraicIndependent_of_card_le_trdeg_adjoin w_full htr.ge
  let emb : κ → ↥(hwV_on.extend (Set.subset_univ _)) := fun j => ⟨wV j, hs_sub ⟨j, rfl⟩⟩
  have hemb : Function.Injective emb := fun a b hab =>
    hwV_lin.injective (congrArg Subtype.val hab)
  exact hw_full_alg.comp emb hemb

/-- Base-change of linear independence from a subfield `k ⊆ K` into `K` inside the `k`-span
of a `K`-linearly independent family `e`. -/
theorem linearIndependent_base_change
    {k : Type*} [Field k] [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → L} {w : κ → L}
    (he : LinearIndependent K e)
    (hw_k : LinearIndependent k w)
    (hw_span : ∀ j, w j ∈ Submodule.span k (Set.range e)) :
    LinearIndependent K w := by
  classical
  have he_k : LinearIndependent k e := he.restrict_scalars' k
  let V_k : Submodule k L := Submodule.span k (Set.range e)
  let b_ek : Module.Basis ι k V_k := Module.Basis.span he_k
  let M : Matrix κ ι k := fun j i => b_ek.repr ⟨w j, hw_span j⟩ i
  have hw_eq : ∀ j, w j = ∑ i : ι, algebraMap k K (M j i) • e i := by
    intro j
    have h1 := b_ek.sum_repr ⟨w j, hw_span j⟩
    have h2 := congrArg V_k.subtype h1
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : (b_ek i : L) = e i := congrArg Subtype.val (Module.Basis.span_apply he_k i)
    rw [hbi, IsScalarTower.algebraMap_smul K (M j i) (e i)]
  have hM_rows : LinearIndependent k (fun j : κ => M j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ j : κ, c j • w j = 0 := by
      have hV : ∑ j : κ, c j • (⟨w j, hw_span j⟩ : V_k) = 0 := by
        apply b_ek.repr.injective
        rw [map_sum, map_zero]
        ext i
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
        simpa [M] using congrFun hc i
      simpa using congrArg V_k.subtype hV
    exact Fintype.linearIndependent_iff.mp hw_k c hsum
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoeff : ∀ i : ι, ∑ j : κ, c j * algebraMap k K (M j i) = 0 := by
    have hre : ∑ i : ι, (∑ j : κ, c j * algebraMap k K (M j i)) • e i = 0 := by
      calc ∑ i : ι, (∑ j : κ, c j * algebraMap k K (M j i)) • e i
          = ∑ i : ι, ∑ j : κ, c j • (algebraMap k K (M j i) • e i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [mul_smul]
        _ = ∑ j : κ, c j • ∑ i : ι, algebraMap k K (M j i) • e i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
        _ = ∑ j : κ, c j • w j := by
              refine Finset.sum_congr rfl fun j _ => by rw [← hw_eq j]
        _ = 0 := hc
    exact Fintype.linearIndependent_iff.mp he _ hre
  intro j₀
  let rowMap : (κ → k) →ₗ[k] (ι → k) :=
    { toFun := fun v i => ∑ j : κ, v j * M j i
      map_add' := fun u v => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hrow_ker : LinearMap.ker rowMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext j
    have hv' : ∑ j' : κ, v j' • M j' = 0 := by
      ext i
      simpa [rowMap] using congrFun (LinearMap.mem_ker.mp hv) i
    exact Fintype.linearIndependent_iff.mp hM_rows v hv' j
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective rowMap hrow_ker
  let N : ι → κ → k := fun i => g (Pi.single i 1)
  have hMN : ∀ j : κ, ∑ i : ι, M j i * N i j₀ = if j = j₀ then 1 else 0 := by
    intro j
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single j 1)) j₀
    have hrow_single : rowMap (Pi.single j 1) = ∑ i : ι, (M j i) • Pi.single i (1 : k) := by
      ext i'
      simp [rowMap, Pi.single_apply]
    rw [LinearMap.comp_apply, hrow_single, map_sum] at h1
    simp only [map_smul, LinearMap.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h1
    convert h1 using 1
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Ne.symm hj]
  have hcalc : ∑ i : ι, (∑ j : κ, c j * algebraMap k K (M j i)) * algebraMap k K (N i j₀) = 0 := by
    simp [hcoeff]
  have hre2 : ∑ i : ι, (∑ j : κ, c j * algebraMap k K (M j i)) * algebraMap k K (N i j₀) = c j₀ := by
    calc ∑ i : ι, (∑ j : κ, c j * algebraMap k K (M j i)) * algebraMap k K (N i j₀)
        = ∑ i : ι, ∑ j : κ, c j * algebraMap k K (M j i * N i j₀) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      _ = ∑ j : κ, c j * algebraMap k K (∑ i : ι, M j i * N i j₀) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [map_sum, Finset.mul_sum]
      _ = ∑ j : κ, c j * (if j = j₀ then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [hMN j]
              split_ifs <;> simp
      _ = c j₀ := by simp
  rw [← hre2, hcalc]

/-- Block base-change of algebraic independence (driving Corollary 1.6(1)). -/
theorem algebraicIndependent_sumElim_of_block_subspan
    {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    [Algebra k₁ K] [Algebra k₁ L] [IsScalarTower k₁ K L]
    [Algebra k₂ K] [Algebra k₂ L] [IsScalarTower k₂ K L]
    {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
    {e₁ : ι₁ → L} {e₂ : ι₂ → L} {v : κ₁ → L} {u : κ₂ → L}
    (he : AlgebraicIndependent K (Sum.elim e₁ e₂))
    (hv_k : LinearIndependent k₁ v)
    (hv_span : ∀ i, v i ∈ Submodule.span k₁ (Set.range e₁))
    (hu_k : LinearIndependent k₂ u)
    (hu_span : ∀ j, u j ∈ Submodule.span k₂ (Set.range e₂)) :
    AlgebraicIndependent K (Sum.elim v u) := by
  have he_lin : LinearIndependent K (Sum.elim e₁ e₂) := he.linearIndependent
  have he1_lin : LinearIndependent K e₁ := he_lin.comp Sum.inl Sum.inl_injective
  have he2_lin : LinearIndependent K e₂ := he_lin.comp Sum.inr Sum.inr_injective
  have hv_K : LinearIndependent K v := linearIndependent_base_change he1_lin hv_k hv_span
  have hu_K : LinearIndependent K u := linearIndependent_base_change he2_lin hu_k hu_span
  have hv_spanK : ∀ i, v i ∈ Submodule.span K (Set.range e₁) := fun i => by
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
      (fun c a _ ha => by
        rw [← IsScalarTower.algebraMap_smul K c a]
        exact Submodule.smul_mem _ _ ha) (hv_span i)
    rintro y ⟨t, rfl⟩
    exact Submodule.subset_span ⟨t, rfl⟩
  have hu_spanK : ∀ j, u j ∈ Submodule.span K (Set.range e₂) := fun j => by
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
      (fun c a _ ha => by
        rw [← IsScalarTower.algebraMap_smul K c a]
        exact Submodule.smul_mem _ _ ha) (hu_span j)
    rintro y ⟨t, rfl⟩
    exact Submodule.subset_span ⟨t, rfl⟩
  have hdisj : Disjoint (Submodule.span K (Set.range e₁)) (Submodule.span K (Set.range e₂)) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
    obtain ⟨c1, rfl⟩ := hx1
    obtain ⟨c2, hc2⟩ := hx2
    have hsum : ∑ i : ι₁ ⊕ ι₂, (Sum.elim c1 (fun j => -c2 j) i) • (Sum.elim e₁ e₂ i) = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, hc2, add_neg_cancel]
    have hzero := Fintype.linearIndependent_iff.mp he_lin _ hsum
    have hc1_zero : ∀ i : ι₁, c1 i = 0 := fun i => by simpa using hzero (Sum.inl i)
    simp [hc1_zero]
  have hvu_lin : LinearIndependent K (Sum.elim v u) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have h1_mem : ∑ i : κ₁, c (Sum.inl i) • v i ∈ Submodule.span K (Set.range e₁) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv_spanK i)
    have h2_mem : -(∑ j : κ₂, c (Sum.inr j) • u j) ∈ Submodule.span K (Set.range e₂) :=
      Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu_spanK j))
    have heq : ∑ i : κ₁, c (Sum.inl i) • v i = -(∑ j : κ₂, c (Sum.inr j) • u j) :=
      eq_neg_of_add_eq_zero_left hc
    have h1_zero : ∑ i : κ₁, c (Sum.inl i) • v i = 0 :=
      Submodule.disjoint_def.mp hdisj _ h1_mem (heq ▸ h2_mem)
    have h2_zero : ∑ j : κ₂, c (Sum.inr j) • u j = 0 := by
      have : -(∑ j : κ₂, c (Sum.inr j) • u j) = 0 := heq ▸ h1_zero
      exact neg_eq_zero.mp this
    intro x
    cases x with
    | inl i => exact Fintype.linearIndependent_iff.mp hv_K (fun i => c (Sum.inl i)) h1_zero i
    | inr j => exact Fintype.linearIndependent_iff.mp hu_K (fun j => c (Sum.inr j)) h2_zero j
  have hvu_span : ∀ x : κ₁ ⊕ κ₂, Sum.elim v u x ∈ Submodule.span K (Set.range (Sum.elim e₁ e₂)) := by
    intro x
    cases x with
    | inl i =>
      exact Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨Sum.inl t, rfl⟩) (hv_spanK i)
    | inr j =>
      exact Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨Sum.inr t, rfl⟩) (hu_spanK j)
  exact algebraicIndependent_of_linearIndependent_in_span he hvu_lin hvu_span

end TranscendenceCore

/-! ## Track B Paper Deliverables (`M_FourField`, `T13`, `C14`, `T15`, `M_EllPi`, `C16a`) -/

/-- `M_FourField`: Four-field transcendence-degree additivity and mutual algebraic independence
over any field `K`. -/
theorem four_field_additivity_pure_proved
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
  let E : Fin 4 → IntermediateField K L := ![F₁, F₂, F₃, F₄]
  let d : Fin 4 → ℕ := ![d₁, d₂, d₃, d₄]
  have hjoin : (⨆ i : Fin 4, E i) = F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄ := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      fin_cases i
      · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans le_sup_left
      · exact le_sup_right
    · exact sup_le (sup_le (sup_le (le_iSup E 0) (le_iSup E 1)) (le_iSup E 2)) (le_iSup E 3)
  have hsum : ∑ i : Fin 4, d i = d₁ + d₂ + d₃ + d₄ := by
    simp [d, Fin.sum_univ_four, add_assoc]
  have hub : ∀ i : Fin 4, trdeg K (E i) ≤ d i := by
    intro i; fin_cases i <;> assumption
  have hlow' : ((∑ i : Fin 4, d i : ℕ) : Cardinal) ≤ trdeg K ↥(⨆ i : Fin 4, E i) := by
    rw [hsum, (IntermediateField.equivOfEq hjoin).trdeg_eq]
    exact hge
  obtain ⟨hS, hi⟩ := fin_family_additivity E d hub hlow'
  have htot : trdeg K ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) = ((d₁ + d₂ + d₃ + d₄ : ℕ) : Cardinal) := by
    have huniv := hS Finset.univ
    have hEq : (⨆ i ∈ (Finset.univ : Finset (Fin 4)), E i) = F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄ := by
      simpa using hjoin
    rw [(IntermediateField.equivOfEq hEq).trdeg_eq, hsum] at huniv
    exact huniv
  have he1 : trdeg K F₁ = d₁ := hi 0
  have he2 : trdeg K F₂ = d₂ := hi 1
  have he3 : trdeg K F₃ = d₃ := hi 2
  have he4 : trdeg K F₄ = d₄ := hi 3
  refine ⟨htot, he1, he2, he3, he4, ?_, ?_⟩
  · let hle1 : F₁ ≤ F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄ := le_sup_left.trans (le_sup_left.trans le_sup_left)
    let : Algebra F₁ ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) :=
      (IntermediateField.inclusion hle1).toRingHom.toAlgebra
    have : IsScalarTower K F₁ ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [(extendScalarsEquiv hle1).trdeg_eq]
    have hadd := trdeg_add_eq K F₁ (A := ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄))
    rw [he1, htot] at hadd
    have hfin : trdeg F₁ ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) < Cardinal.aleph0 := by
      calc trdeg F₁ ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄)
          ≤ (d₁ : Cardinal) + trdeg F₁ ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) := le_add_self
        _ = ((d₁ + d₂ + d₃ + d₄ : ℕ) : Cardinal) := hadd
        _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hm] at hadd ⊢
    norm_cast at hadd ⊢
    omega
  · have h134 : (⨆ i ∈ ({0, 2, 3} : Finset (Fin 4)), E i) = F₁ ⊔ F₃ ⊔ F₄ := by
      apply le_antisymm
      · refine iSup₂_le fun i hi => ?_
        fin_cases i
        · exact le_sup_left.trans le_sup_left
        · simp at hi
        · exact le_sup_right.trans le_sup_left
        · exact le_sup_right
      · exact sup_le (sup_le (le_iSup₂ (f := fun j _ => E j) (0 : Fin 4) (by simp))
          (le_iSup₂ (f := fun j _ => E j) (2 : Fin 4) (by simp)))
          (le_iSup₂ (f := fun j _ => E j) (3 : Fin 4) (by simp))
    have htr134 : trdeg K ↥(F₁ ⊔ F₃ ⊔ F₄) = ((d₁ + d₃ + d₄ : ℕ) : Cardinal) := by
      have h := hS {0, 2, 3}
      rw [(IntermediateField.equivOfEq h134).trdeg_eq] at h
      simpa [d, add_assoc] using h
    let hle134 : F₁ ⊔ F₃ ⊔ F₄ ≤ F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄ :=
      sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
        (le_sup_right.trans le_sup_left)) le_sup_right
    let : Algebra ↥(F₁ ⊔ F₃ ⊔ F₄) ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) :=
      (IntermediateField.inclusion hle134).toRingHom.toAlgebra
    have : IsScalarTower K ↥(F₁ ⊔ F₃ ⊔ F₄) ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [(extendScalarsEquiv hle134).trdeg_eq]
    have hadd := trdeg_add_eq K ↥(F₁ ⊔ F₃ ⊔ F₄) (A := ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄))
    rw [htr134, htot] at hadd
    have hfin : trdeg ↥(F₁ ⊔ F₃ ⊔ F₄) ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) < Cardinal.aleph0 := by
      calc trdeg ↥(F₁ ⊔ F₃ ⊔ F₄) ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄)
          ≤ ((d₁ + d₃ + d₄ : ℕ) : Cardinal) +
              trdeg ↥(F₁ ⊔ F₃ ⊔ F₄) ↥(F₁ ⊔ F₂ ⊔ F₃ ⊔ F₄) := le_add_self
        _ = ((d₁ + d₂ + d₃ + d₄ : ℕ) : Cardinal) := hadd
        _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hm] at hadd ⊢
    norm_cast at hadd ⊢
    omega

/-- `T13`: Theorem 1.3(1)--(2) — Full Split Semi-Abelian Lindemann--Weierstrass Theorem,
including exact four-field transcendence equality and the rational-function independence
conclusion for simple `A`. -/
theorem theorem_1_3_abelian_lindemann_weierstrass_proved
    {Qbar : IntermediateField ℚ ℂ}
    (F_P0 F_P F_zeta F_exp : IntermediateField Qbar ℂ)
    (dimG dimX r : ℕ)
    (h_P0 : Algebra.trdeg Qbar F_P0 ≤ (dimG : Cardinal))
    (h_P : Algebra.trdeg Qbar F_P ≤ (dimX : Cardinal))
    (h_zeta : Algebra.trdeg Qbar F_zeta ≤ (dimX : Cardinal))
    (h_exp : Algebra.trdeg Qbar F_exp ≤ (r : Cardinal))
    (h_schanuel : ((dimG + 2 * dimX + r : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp)) :
    Algebra.trdeg Qbar ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp) = ((dimG + 2 * dimX + r : ℕ) : Cardinal) ∧
    Algebra.trdeg Qbar F_P0 = (dimG : Cardinal) ∧
    Algebra.trdeg Qbar F_P = (dimX : Cardinal) ∧
    Algebra.trdeg Qbar F_zeta = (dimX : Cardinal) ∧
    Algebra.trdeg Qbar F_exp = (r : Cardinal) ∧
    Algebra.trdeg F_P0
      ↥(IntermediateField.extendScalars
          (show F_P0 ≤ F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp from
            le_sup_left.trans (le_sup_left.trans le_sup_left))) =
      ((2 * dimX + r : ℕ) : Cardinal) ∧
    (∀ (g m : ℕ), dimX = g * m →
      ∀ (ratVals : Fin (g * m) → ℂ),
        (∀ j, ratVals j ∈ F_P) →
        AlgebraicIndependent Qbar ratVals →
        AlgebraicIndependent ↥(F_P0 ⊔ F_zeta ⊔ F_exp) ratVals) := by
  have hsum : dimG + dimX + dimX + r = dimG + 2 * dimX + r := by omega
  have hsum2 : dimX + dimX + r = 2 * dimX + r := by omega
  have hge' : ((dimG + dimX + dimX + r : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp) := by
    rwa [hsum]
  obtain ⟨htot, h1, h2, h3, h4, hrel1, hrel2⟩ :=
    four_field_additivity_pure_proved F_P0 F_P F_zeta F_exp dimG dimX dimX r
      h_P0 h_P h_zeta h_exp hge'
  rw [hsum] at htot
  rw [hsum2] at hrel1
  refine ⟨htot, h1, h2, h3, h4, hrel1, ?_⟩
  intro g m hgm ratVals hmem hind
  subst hgm
  let C : IntermediateField Qbar ℂ := F_P0 ⊔ F_zeta ⊔ F_exp
  let Kf : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar (Set.range ratVals)
  have hKf_le : Kf ≤ F_P :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
  have hKf_tr : trdeg Qbar Kf = (g * m : ℕ) := by
    simpa using trdeg_intermediateField_adjoin_range_eq_card hind
  have hFP_alg : ∀ x ∈ F_P, IsAlgebraic Kf x := by
    let : Algebra Kf F_P := (IntermediateField.inclusion hKf_le).toRingHom.toAlgebra
    have : IsScalarTower Qbar Kf F_P := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hadd := trdeg_add_eq Qbar Kf (A := F_P)
    rw [hKf_tr, h2] at hadd
    have hzero : trdeg Kf F_P = 0 := by
      have hfin : trdeg Kf F_P < Cardinal.aleph0 := by
        calc trdeg Kf F_P ≤ ((g * m : ℕ) : Cardinal) + trdeg Kf F_P := le_add_self
          _ = ((g * m : ℕ) : Cardinal) := hadd
          _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hk] at hadd ⊢
      norm_cast at hadd ⊢
      omega
    have hAlg : Algebra.IsAlgebraic Kf F_P := (trdeg_eq_zero_iff (R := Kf) (A := F_P)).mp hzero
    intro x hx
    obtain ⟨p, hp0, hpx⟩ := hAlg.isAlgebraic ⟨x, hx⟩
    refine ⟨p, hp0, ?_⟩
    have hcomp : (IntermediateField.val F_P).toRingHom.comp (algebraMap Kf F_P) =
        algebraMap Kf ℂ := rfl
    have hval := congrArg (IntermediateField.val F_P) hpx
    rw [Polynomial.aeval_def, ← hcomp]
    change Polynomial.eval₂ ((IntermediateField.val F_P).toRingHom.comp (algebraMap Kf F_P))
      ((IntermediateField.val F_P).toRingHom ⟨x, hx⟩) p = 0
    rw [← Polynomial.hom_eval₂]
    simpa [Polynomial.aeval_def] using hval
  have hsup_eq : C ⊔ F_P = F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp := by
    simp only [C]; ac_rfl
  have hmut : trdeg Qbar ↥(C ⊔ Kf) = trdeg Qbar ↥(C ⊔ F_P) := by
    apply trdeg_eq_of_mutually_isAlgebraic
    · intro x hx
      let S : IntermediateField Qbar ℂ :=
        { carrier := {y : ℂ | IsAlgebraic ↥(C ⊔ Kf) y}
          zero_mem' := isAlgebraic_zero
          one_mem' := isAlgebraic_one
          add_mem' := fun {a b} ha hb => ha.add hb
          mul_mem' := fun {a b} ha hb => ha.mul hb
          inv_mem' := fun {a} ha => ha.inv
          algebraMap_mem' := fun c => by
            have : algebraMap Qbar ℂ c = algebraMap ↥(C ⊔ Kf) ℂ (algebraMap Qbar ↥(C ⊔ Kf) c) := rfl
            rw [this]
            exact isAlgebraic_algebraMap _ }
      have hle : C ⊔ F_P ≤ S := sup_le
        (fun y hy => isAlgebraic_algebraMap (⟨y, (le_sup_left : C ≤ C ⊔ Kf) hy⟩ : ↥(C ⊔ Kf)))
        (fun y hy => by
          obtain ⟨p, hp0, hpy⟩ := hFP_alg y hy
          let incl : Kf →ₐ[Qbar] ↥(C ⊔ Kf) := IntermediateField.inclusion le_sup_right
          refine ⟨p.map incl.toRingHom, ?_, ?_⟩
          · intro hpz
            apply hp0
            have hinj : Function.Injective incl.toRingHom := fun a b hab =>
              Subtype.ext (congrArg (fun z : ↥(C ⊔ Kf) => (z : ℂ)) hab)
            exact Polynomial.map_injective incl.toRingHom hinj (by simpa using hpz)
          · have hcomp : (algebraMap ↥(C ⊔ Kf) ℂ).comp incl.toRingHom = algebraMap Kf ℂ := by
              ext z; rfl
            rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
            exact hpy)
      exact hle hx
    · intro x hx
      have hx' : x ∈ C ⊔ F_P := sup_le_sup_left hKf_le C hx
      exact isAlgebraic_algebraMap (⟨x, hx'⟩ : ↥(C ⊔ F_P))
  have hC_tr : trdeg Qbar C = ((dimG + g * m + r : ℕ) : Cardinal) := by
    let hleC : C ≤ F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp :=
      sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
        (le_sup_right.trans le_sup_left)) le_sup_right
    let : Algebra C ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp) :=
      (IntermediateField.inclusion hleC).toRingHom.toAlgebra
    have : IsScalarTower Qbar C ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hrel2' : trdeg C ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp) = ((g * m : ℕ) : Cardinal) := by
      rw [← (extendScalarsEquiv hleC).trdeg_eq]
      exact hrel2
    have hadd := trdeg_add_eq Qbar C (A := ↥(F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp))
    rw [hrel2', htot] at hadd
    have hfin : trdeg Qbar C < Cardinal.aleph0 := by
      calc trdeg Qbar C ≤ trdeg Qbar C + ((g * m : ℕ) : Cardinal) := le_self_add
        _ = ((dimG + 2 * (g * m) + r : ℕ) : Cardinal) := hadd
        _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hk] at hadd ⊢
    norm_cast at hadd ⊢
    omega
  have hlowC : ((dimG + g * m + r + Fintype.card (Fin (g * m)) : ℕ) : Cardinal) ≤
      trdeg Qbar ↥(C ⊔ IntermediateField.adjoin Qbar (Set.range ratVals)) := by
    rw [hmut, (IntermediateField.equivOfEq hsup_eq).trdeg_eq, htot, Fintype.card_fin]
    have hnat : dimG + g * m + r + g * m = dimG + 2 * (g * m) + r := by omega
    rw [hnat]
  exact algebraicIndependent_over_intermediateField_of_trdeg C (dimG + g * m + r) hC_tr ratVals hlowC

/-- Helper: if `a ^ 2 ∈ E` for an intermediate field `E ⊆ ℂ`, then `IsAlgebraic E a`. -/
private lemma isAlgebraic_of_sq_mem {Qbar : IntermediateField ℚ ℂ} {E : IntermediateField Qbar ℂ}
    {a : ℂ} (ha2 : a ^ 2 ∈ E) : IsAlgebraic E a := by
  let c : E := ⟨a ^ 2, ha2⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.C c, ?_, ?_⟩
  · intro h0
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
      Polynomial.coeff_C, OfNat.ofNat_ne_zero, ite_false, sub_zero, Polynomial.coeff_zero] at h2
    exact one_ne_zero h2
  · simp [c]

/-- Full Non-CM and CM Split Semi-Elliptic Lindemann--Weierstrass (algebraic-independence part). -/
theorem corollary_1_4_elliptic_lw_bw25_conj23_proved
    {Qbar : IntermediateField ℚ ℂ}
    (F_P0 : IntermediateField Qbar ℂ) (dimG n s : ℕ)
    (expT : Fin s → ℂ) (wpVal wpDerivVal zetaCoord classicalZeta : Fin n → ℂ)
    (hshift : WeierstrassShiftData Qbar n wpVal wpDerivVal zetaCoord classicalZeta)
    (h_P0 : Algebra.trdeg Qbar F_P0 ≤ (dimG : Cardinal))
    (h_schanuel : ((dimG + 2 * n + s : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar
        ↥(F_P0 ⊔
          IntermediateField.adjoin Qbar (Set.range wpVal ∪ Set.range wpDerivVal) ⊔
          IntermediateField.adjoin Qbar (Set.range zetaCoord) ⊔
          IntermediateField.adjoin Qbar (Set.range expT))) :
    AlgebraicIndependent F_P0 (Sum.elim expT (Sum.elim wpVal classicalZeta)) ∧
    AlgebraicIndependent Qbar (Sum.elim expT (Sum.elim wpVal classicalZeta)) := by
  -- Four-field additivity + Weierstrass shift invariance.
  let F_wp : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar (Set.range wpVal)
  let F_P : IntermediateField Qbar ℂ :=
    IntermediateField.adjoin Qbar (Set.range wpVal ∪ Set.range wpDerivVal)
  let F_zeta : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar (Set.range zetaCoord)
  let F_exp : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar (Set.range expT)
  have hwpDeriv_alg_in : ∀ (E : IntermediateField Qbar ℂ) (i : Fin n),
      wpVal i ∈ E → IsAlgebraic E (wpDerivVal i) := by
    intro E i hwp
    apply isAlgebraic_of_sq_mem
    rw [hshift.weierstrass_eq i]
    have hg2 : hshift.g₂ ∈ E := IntermediateField.algebraMap_mem E ⟨hshift.g₂, hshift.g₂_mem⟩
    have hg3 : hshift.g₃ ∈ E := IntermediateField.algebraMap_mem E ⟨hshift.g₃, hshift.g₃_mem⟩
    have h4 : (4 : ℂ) ∈ E := IntermediateField.algebraMap_mem E (4 : Qbar)
    exact sub_mem (sub_mem (mul_mem h4 (pow_mem hwp 3)) (mul_mem hg2 hwp)) hg3
  have hFP_eq_Fwp : trdeg Qbar F_P = trdeg Qbar F_wp := by
    apply trdeg_eq_of_mutually_isAlgebraic
    · intro x hx
      have hle : F_wp ≤ F_P :=
        IntermediateField.adjoin_le_iff.mpr
          (Set.subset_union_left.trans (IntermediateField.subset_adjoin Qbar _))
      exact isAlgebraic_algebraMap (⟨x, hle hx⟩ : F_P)
    · intro x hx
      let S : IntermediateField Qbar ℂ :=
        { carrier := {y : ℂ | IsAlgebraic F_wp y}
          zero_mem' := isAlgebraic_zero
          one_mem' := isAlgebraic_one
          add_mem' := fun {a b} ha hb => ha.add hb
          mul_mem' := fun {a b} ha hb => ha.mul hb
          inv_mem' := fun {a} ha => ha.inv
          algebraMap_mem' := fun c => by
            have : algebraMap Qbar ℂ c = algebraMap F_wp ℂ (algebraMap Qbar F_wp c) := rfl
            rw [this]
            exact isAlgebraic_algebraMap _ }
      have hle : F_P ≤ S := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact isAlgebraic_algebraMap
            (⟨wpVal i, IntermediateField.subset_adjoin Qbar (Set.range wpVal) ⟨i, rfl⟩⟩ : F_wp)
        · exact hwpDeriv_alg_in F_wp i
            (IntermediateField.subset_adjoin Qbar (Set.range wpVal) ⟨i, rfl⟩)
      exact hle hx
  have h_P : trdeg Qbar F_P ≤ (n : Cardinal) := by
    rw [hFP_eq_Fwp]
    simpa using trdeg_intermediateField_adjoin_range_le_card (K := Qbar) wpVal
  have h_zeta : trdeg Qbar F_zeta ≤ (n : Cardinal) := by
    simpa using trdeg_intermediateField_adjoin_range_le_card (K := Qbar) zetaCoord
  have h_exp : trdeg Qbar F_exp ≤ (s : Cardinal) := by
    simpa using trdeg_intermediateField_adjoin_range_le_card (K := Qbar) expT
  obtain ⟨htot, hP0_eq, _, _, _, _, _⟩ :=
    theorem_1_3_abelian_lindemann_weierstrass_proved F_P0 F_P F_zeta F_exp dimG n s
      h_P0 h_P h_zeta h_exp h_schanuel
  -- Now compare `F_lhs = F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp` with
  -- `F_rhs = F_P0 ⊔ Qbar(expT, wpVal, classicalZeta)` via mutual algebraic closure.
  let F_lhs : IntermediateField Qbar ℂ := F_P0 ⊔ F_P ⊔ F_zeta ⊔ F_exp
  let tup := Sum.elim expT (Sum.elim wpVal classicalZeta)
  let F_rhs : IntermediateField Qbar ℂ := F_P0 ⊔ IntermediateField.adjoin Qbar (Set.range tup)
  have h_exp_in_rhs : ∀ j, expT j ∈ F_rhs := fun j =>
    (le_sup_right : IntermediateField.adjoin Qbar (Set.range tup) ≤ F_rhs)
      (IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩)
  have h_wp_in_rhs : ∀ i, wpVal i ∈ F_rhs := fun i =>
    (le_sup_right : IntermediateField.adjoin Qbar (Set.range tup) ≤ F_rhs)
      (IntermediateField.subset_adjoin _ _ ⟨Sum.inr (Sum.inl i), rfl⟩)
  have h_cz_in_rhs : ∀ i, classicalZeta i ∈ F_rhs := fun i =>
    (le_sup_right : IntermediateField.adjoin Qbar (Set.range tup) ≤ F_rhs)
      (IntermediateField.subset_adjoin _ _ ⟨Sum.inr (Sum.inr i), rfl⟩)
  have h_exp_in_lhs : ∀ j, expT j ∈ F_lhs := fun j =>
    (le_sup_right : F_exp ≤ F_lhs) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  have h_wp_in_lhs : ∀ i, wpVal i ∈ F_lhs := fun i =>
    ((le_sup_right : F_P ≤ F_P0 ⊔ F_P).trans (le_sup_left.trans le_sup_left))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩))
  have h_wpd_in_lhs : ∀ i, wpDerivVal i ∈ F_lhs := fun i =>
    ((le_sup_right : F_P ≤ F_P0 ⊔ F_P).trans (le_sup_left.trans le_sup_left))
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
  have h_zc_in_lhs : ∀ i, zetaCoord i ∈ F_lhs := fun i =>
    ((le_sup_right : F_zeta ≤ F_P0 ⊔ F_P ⊔ F_zeta).trans le_sup_left)
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have h_shift_alg_in : ∀ (E : IntermediateField Qbar ℂ) (i : Fin n),
      wpVal i ∈ E → IsAlgebraic E (wpDerivVal i) →
      IsAlgebraic E (zetaCoord i + classicalZeta i) := by
    intro E i hwp hwpd
    let B : IntermediateField Qbar ℂ := IntermediateField.adjoin Qbar {wpVal i, wpDerivVal i}
    have hEB : ∀ y ∈ B, IsAlgebraic E y := by
      let S : IntermediateField Qbar ℂ :=
        { carrier := {y : ℂ | IsAlgebraic E y}
          zero_mem' := isAlgebraic_zero
          one_mem' := isAlgebraic_one
          add_mem' := fun {a b} ha hb => ha.add hb
          mul_mem' := fun {a b} ha hb => ha.mul hb
          inv_mem' := fun {a} ha => ha.inv
          algebraMap_mem' := fun c => by
            have : algebraMap Qbar ℂ c = algebraMap E ℂ (algebraMap Qbar E c) := rfl
            rw [this]
            exact isAlgebraic_algebraMap _ }
      have hle : B ≤ S := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact isAlgebraic_algebraMap (⟨wpVal i, hwp⟩ : E)
        · rcases Set.mem_singleton_iff.mp hy' with rfl
          exact hwpd
      exact fun y hy => hle hy
    exact hEB _ (hshift.shift_algebraic_proved i).2.1
  have h_mut : trdeg Qbar F_lhs = trdeg Qbar F_rhs := by
    apply trdeg_eq_of_mutually_isAlgebraic
    · intro x hx
      let S : IntermediateField Qbar ℂ :=
        { carrier := {y : ℂ | IsAlgebraic F_lhs y}
          zero_mem' := isAlgebraic_zero
          one_mem' := isAlgebraic_one
          add_mem' := fun {a b} ha hb => ha.add hb
          mul_mem' := fun {a b} ha hb => ha.mul hb
          inv_mem' := fun {a} ha => ha.inv
          algebraMap_mem' := fun c => by
            have : algebraMap Qbar ℂ c = algebraMap F_lhs ℂ (algebraMap Qbar F_lhs c) := rfl
            rw [this]
            exact isAlgebraic_algebraMap _ }
      have hle : F_rhs ≤ S := by
        refine sup_le ?_ ?_
        · intro y hy
          have hy' : y ∈ F_lhs :=
            (le_sup_left.trans (le_sup_left.trans le_sup_left) : F_P0 ≤ F_lhs) hy
          exact isAlgebraic_algebraMap (⟨y, hy'⟩ : F_lhs)
        · rw [IntermediateField.adjoin_le_iff]
          rintro y ⟨idx, rfl⟩
          rcases idx with j | (i | i)
          · exact isAlgebraic_algebraMap (⟨expT j, h_exp_in_lhs j⟩ : F_lhs)
          · exact isAlgebraic_algebraMap (⟨wpVal i, h_wp_in_lhs i⟩ : F_lhs)
          · have hsum_alg : IsAlgebraic F_lhs (zetaCoord i + classicalZeta i) :=
              h_shift_alg_in F_lhs i (h_wp_in_lhs i)
                (isAlgebraic_algebraMap (⟨wpDerivVal i, h_wpd_in_lhs i⟩ : F_lhs))
            have hzc_alg : IsAlgebraic F_lhs (zetaCoord i) :=
              isAlgebraic_algebraMap (⟨zetaCoord i, h_zc_in_lhs i⟩ : F_lhs)
            have hcz_eq : classicalZeta i = (zetaCoord i + classicalZeta i) - zetaCoord i := by ring
            change IsAlgebraic F_lhs (classicalZeta i)
            rw [hcz_eq]
            exact hsum_alg.sub hzc_alg
      exact hle hx
    · intro x hx
      let S : IntermediateField Qbar ℂ :=
        { carrier := {y : ℂ | IsAlgebraic F_rhs y}
          zero_mem' := isAlgebraic_zero
          one_mem' := isAlgebraic_one
          add_mem' := fun {a b} ha hb => ha.add hb
          mul_mem' := fun {a b} ha hb => ha.mul hb
          inv_mem' := fun {a} ha => ha.inv
          algebraMap_mem' := fun c => by
            have : algebraMap Qbar ℂ c = algebraMap F_rhs ℂ (algebraMap Qbar F_rhs c) := rfl
            rw [this]
            exact isAlgebraic_algebraMap _ }
      have hle : F_lhs ≤ S := by
        refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
        · intro y hy
          exact isAlgebraic_algebraMap (⟨y, (le_sup_left : F_P0 ≤ F_rhs) hy⟩ : F_rhs)
        · rw [IntermediateField.adjoin_le_iff]
          rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact isAlgebraic_algebraMap (⟨wpVal i, h_wp_in_rhs i⟩ : F_rhs)
          · exact hwpDeriv_alg_in F_rhs i (h_wp_in_rhs i)
        · rw [IntermediateField.adjoin_le_iff]
          rintro y ⟨i, rfl⟩
          have hsum_alg : IsAlgebraic F_rhs (zetaCoord i + classicalZeta i) :=
            h_shift_alg_in F_rhs i (h_wp_in_rhs i) (hwpDeriv_alg_in F_rhs i (h_wp_in_rhs i))
          have hcz_alg : IsAlgebraic F_rhs (classicalZeta i) :=
            isAlgebraic_algebraMap (⟨classicalZeta i, h_cz_in_rhs i⟩ : F_rhs)
          have hzc_eq : zetaCoord i = (zetaCoord i + classicalZeta i) - classicalZeta i := by ring
          change IsAlgebraic F_rhs (zetaCoord i)
          rw [hzc_eq]
          exact hsum_alg.sub hcz_alg
        · rw [IntermediateField.adjoin_le_iff]
          rintro y ⟨j, rfl⟩
          exact isAlgebraic_algebraMap (⟨expT j, h_exp_in_rhs j⟩ : F_rhs)
      exact hle hx
  have htr_rhs : trdeg Qbar F_rhs = ((dimG + Fintype.card (Fin s ⊕ (Fin n ⊕ Fin n)) : ℕ) : Cardinal) := by
    rw [← h_mut, htot]
    have hcard : dimG + Fintype.card (Fin s ⊕ (Fin n ⊕ Fin n)) = dimG + 2 * n + s := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hcard]
  have hind_FP0 : AlgebraicIndependent F_P0 tup :=
    algebraicIndependent_over_intermediateField_of_trdeg F_P0 dimG hP0_eq tup htr_rhs.ge
  exact ⟨hind_FP0, algebraicIndependent_restrict_base hind_FP0⟩

/-- `T15`: Theorem 1.5 — Algebraic Independence of Split Semi-Abelian Logarithms over `Qbar(P_0)`. -/
theorem theorem_1_5_semi_abelian_logarithms_proved
    {Qbar : IntermediateField ℚ ℂ}
    (F_P0 : IntermediateField Qbar ℂ) (dimG g m r : ℕ)
    (allLogs : Fin (2 * g * m + r) → ℂ)
    (h_base0 : Algebra.trdeg Qbar F_P0 = (dimG : Cardinal))
    (h_baseAll : Algebra.trdeg Qbar
      ↥(F_P0 ⊔ IntermediateField.adjoin Qbar (Set.range allLogs)) =
      ((dimG + 2 * g * m + r : ℕ) : Cardinal)) :
    AlgebraicIndependent F_P0 allLogs := by
  have hlow : ((dimG + Fintype.card (Fin (2 * g * m + r)) : ℕ) : Cardinal) ≤
      trdeg Qbar ↥(F_P0 ⊔ IntermediateField.adjoin Qbar (Set.range allLogs)) := by
    rw [h_baseAll, Fintype.card_fin]
    have hnat : dimG + (2 * g * m + r) = dimG + 2 * g * m + r := by omega
    rw [hnat]
  exact algebraicIndependent_over_intermediateField_of_trdeg F_P0 dimG h_base0 allLogs hlow

/-- `M_EllPi`: Elliptic non-CM and CM `2πi` Legendre period independence and linear
change-of-basis preservation of algebraic independence. -/
theorem elliptic_period_pi_and_linear_cob_pure_proved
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
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact elliptic_nonCM_period_indep h rfl
  · intro h hcm
    let c₁ : Qbar := ⟨hcm.τ - hcm.τ_bar, sub_mem hcm.τ_mem hcm.τ_bar_mem⟩
    let c₂ : Qbar := ⟨hcm.γ_CM, hcm.γ_CM_mem⟩
    have hc₁ : c₁ ≠ 0 := by
      intro hc
      have h0 : hcm.τ - hcm.τ_bar = 0 := congrArg Subtype.val hc
      exact hcm.τ_ne_conj (sub_eq_zero.mp h0)
    have hleg : ω₂ * η₁ - ω₁ * η₂ =
        algebraMap Qbar ℂ c₁ * ω₁ * η₁ - algebraMap Qbar ℂ c₂ * ω₁ ^ 2 := by
      change ω₂ * η₁ - ω₁ * η₂ = (hcm.τ - hcm.τ_bar) * ω₁ * η₁ - hcm.γ_CM * ω₁ ^ 2
      have hω2 := hcm.ω₂_eq
      have hη2 := hcm.η₂_eq
      linear_combination η₁ * hω2 - ω₁ * hη2
    exact elliptic_CM_period_indep h hc₁ hleg
  · intro k M N v w hv hw_lin hw_span
    have hw_Qbar : LinearIndependent Qbar w :=
      linearIndependent_base_change hv.linearIndependent hw_lin hw_span
    have hw_spanQbar : ∀ j, w j ∈ Submodule.span Qbar (Set.range v) := fun j => by
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun c a _ ha => by
          rw [← IsScalarTower.algebraMap_smul Qbar c a]
          exact Submodule.smul_mem _ _ ha) (hw_span j)
      rintro y ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    exact algebraicIndependent_of_linearIndependent_in_span hv hw_Qbar hw_spanQbar

/-- `C16a`: Corollary 1.6(1) — Algebraic independence of all `k`-independent elliptic logarithms
(including periods) and `ℚ`-independent ordinary logarithms (including `2πi`) over `Qbar`,
covering both non-CM (`b = 2`) and CM (`b = 1`). -/
theorem corollary_1_6_part1_elliptic_logs_with_periods_proved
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
  set θ : ℂ := ω₂ * η₁ - ω₁ * η₂
  have hθ_mem : θ ∈ F_PE :=
    sub_mem (mul_mem h_per_mem.2.1 h_per_mem.2.2.1) (mul_mem h_per_mem.1 h_per_mem.2.2.2)
  rcases h_nonCM_or_CM with ⟨h_nonCM, hv_span⟩ | ⟨h_CM, ⟨hcm⟩, hv_span⟩
  · have hper : AlgebraicIndependent Qbar ![ω₁, ω₂, θ] :=
      (elliptic_period_pi_and_linear_cob_pure_proved ω₁ ω₂ η₁ η₂).1 h_nonCM
    have hle : IntermediateField.adjoin Qbar (Set.range ![ω₁, ω₂, θ]) ≤ F_PE := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h_per_mem.1
      · exact h_per_mem.2.1
      · exact hθ_mem
    have hlogs_sub : AlgebraicIndependent
        (IntermediateField.adjoin Qbar (Set.range ![ω₁, ω₂, θ])) (Sum.elim v' u') :=
      algebraicIndependent_restrict_intermediate hle hlogs
    have htot : AlgebraicIndependent Qbar (Sum.elim ![ω₁, ω₂, θ] (Sum.elim v' u')) :=
      algebraicIndependent_sumElim_of_over_adjoin hper hlogs_sub
    let reidx : (Fin 2 ⊕ Fin d') ⊕ (Fin 1 ⊕ Fin s') → Fin 3 ⊕ (Fin d' ⊕ Fin s') := fun x =>
      match x with
      | Sum.inl (Sum.inl 0) => Sum.inl 0
      | Sum.inl (Sum.inl 1) => Sum.inl 1
      | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
      | Sum.inr (Sum.inl 0) => Sum.inl 2
      | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
    have hreidx_inj : Function.Injective reidx := by
      rintro ((i | j) | (i | j)) ((i' | j') | (i' | j')) h <;>
        (try fin_cases i) <;> (try fin_cases i') <;> simp [reidx] at h ⊢ <;> try exact h
    have hreidx_eq : Sum.elim (Sum.elim ![ω₁, ω₂] v') (Sum.elim ![θ] u') =
        Sum.elim ![ω₁, ω₂, θ] (Sum.elim v' u') ∘ reidx := by
      funext x
      rcases x with (i | j) | (i | j)
      · fin_cases i <;> rfl
      · rfl
      · fin_cases i; rfl
      · rfl
    have hblock : AlgebraicIndependent Qbar
        (Sum.elim (Sum.elim ![ω₁, ω₂] v') (Sum.elim ![θ] u')) := by
      rw [hreidx_eq]
      exact htot.comp reidx hreidx_inj
    exact algebraicIndependent_sumElim_of_block_subspan hblock hv_lin hv_span hu_lin hu_span
  · have hper : AlgebraicIndependent Qbar ![ω₁, θ] :=
      (elliptic_period_pi_and_linear_cob_pure_proved ω₁ ω₂ η₁ η₂).2.1 h_CM hcm
    have hle : IntermediateField.adjoin Qbar (Set.range ![ω₁, θ]) ≤ F_PE := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h_per_mem.1
      · exact hθ_mem
    have hlogs_sub : AlgebraicIndependent
        (IntermediateField.adjoin Qbar (Set.range ![ω₁, θ])) (Sum.elim v' u') :=
      algebraicIndependent_restrict_intermediate hle hlogs
    have htot : AlgebraicIndependent Qbar (Sum.elim ![ω₁, θ] (Sum.elim v' u')) :=
      algebraicIndependent_sumElim_of_over_adjoin hper hlogs_sub
    let reidx : (Fin 1 ⊕ Fin d') ⊕ (Fin 1 ⊕ Fin s') → Fin 2 ⊕ (Fin d' ⊕ Fin s') := fun x =>
      match x with
      | Sum.inl (Sum.inl 0) => Sum.inl 0
      | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
      | Sum.inr (Sum.inl 0) => Sum.inl 1
      | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
    have hreidx_inj : Function.Injective reidx := by
      rintro ((i | j) | (i | j)) ((i' | j') | (i' | j')) h <;>
        (try fin_cases i) <;> (try fin_cases i') <;> simp [reidx] at h ⊢ <;> try exact h
    have hreidx_eq : Sum.elim (Sum.elim ![ω₁] v') (Sum.elim ![θ] u') =
        Sum.elim ![ω₁, θ] (Sum.elim v' u') ∘ reidx := by
      funext x
      rcases x with (i | j) | (i | j)
      · fin_cases i; rfl
      · rfl
      · fin_cases i; rfl
      · rfl
    have hblock : AlgebraicIndependent Qbar
        (Sum.elim (Sum.elim ![ω₁] v') (Sum.elim ![θ] u')) := by
      rw [hreidx_eq]
      exact htot.comp reidx hreidx_inj
    exact algebraicIndependent_sumElim_of_block_subspan hblock hv_lin hv_span hu_lin hu_span

end SemiAbelianSchanuel
