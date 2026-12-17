/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SemiAbelianSchanuel.Defs.Inputs
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Track B (Part 2): Unconditional UFD `2 × 2` Polynomial Determinant Engine for Four Exponentials

Pure-Mathlib unconditional `MvPolynomial` UFD `2 × 2` determinant obstruction and finite-reduction
applications to Ordinary Elliptic, Strong Split Semi-Elliptic, and Strong Abelian Four Exponentials.
-/

namespace SemiAbelianSchanuel

open MvPolynomial

/-- Over a field `K`, every multivariate polynomial of `totalDegree = 1` is irreducible. -/
theorem mvPolynomial_irreducible_of_totalDegree_eq_one
    {σ K : Type*} [Field K] {p : MvPolynomial σ K} (hp : p.totalDegree = 1) :
    Irreducible p := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one hp
  intro x hx
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  obtain ⟨d, hd⟩ : ∃ d, p.coeff d ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (MvPolynomial.ext _ _ fun d => by simp [h d])
  exact isUnit_iff_ne_zero.mpr fun hx0 => hd (by simpa [hx0] using hx d)

/-- Over a field `K`, every multivariate polynomial of `totalDegree = 1` is prime
in the unique factorization domain `MvPolynomial σ K`. -/
theorem mvPolynomial_prime_of_totalDegree_eq_one
    {σ K : Type*} [Field K] {p : MvPolynomial σ K} (hp : p.totalDegree = 1) :
    Prime p := by
  classical
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (mvPolynomial_irreducible_of_totalDegree_eq_one hp)

/-- If `p` has `totalDegree = 1`, `q ≠ 0` has `totalDegree ≤ 1`, and `p ∣ q`,
then `q = C c * p` for some nonzero scalar `c : K`. -/
theorem mvPolynomial_eq_C_mul_of_dvd_of_totalDegree_le_one
    {σ K : Type*} [Field K] {p q : MvPolynomial σ K}
    (hp : p.totalDegree = 1) (hq : q.totalDegree ≤ 1) (hq0 : q ≠ 0) (hdvd : p ∣ q) :
    ∃ c : K, c ≠ 0 ∧ q = C c * p := by
  obtain ⟨r, rfl⟩ := hdvd
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hq0
  have hdeg : (p * r).totalDegree = p.totalDegree + r.totalDegree :=
    MvPolynomial.totalDegree_mul_of_isDomain hp0 hr0
  have hr_deg : r.totalDegree = 0 := by omega
  have hrC : r = C (r.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hr_deg
  have hc0 : r.coeff 0 ≠ 0 := by
    intro h
    exact hr0 (by rw [hrC, h, map_zero])
  exact ⟨r.coeff 0, hc0, by rw [← hrC, mul_comm]⟩

/-- Unconditional UFD `2 × 2` determinant factorization for nonzero affine-linear polynomials
over a field `K`: `L₁₁ * L₂₂ = L₁₂ * L₂₁` with `totalDegree ≤ 1` forces either proportional
columns or proportional rows over `Kˣ`. -/
theorem ufd_two_by_two_factorization
    {σ K : Type*} [Field K]
    {L11 L12 L21 L22 : MvPolynomial σ K}
    (h11_0 : L11 ≠ 0) (h12_0 : L12 ≠ 0) (h21_0 : L21 ≠ 0) (h22_0 : L22 ≠ 0)
    (h11_d : L11.totalDegree ≤ 1) (h12_d : L12.totalDegree ≤ 1)
    (h21_d : L21.totalDegree ≤ 1) (h22_d : L22.totalDegree ≤ 1)
    (hdet : L11 * L22 = L12 * L21) :
    ∃ c : K, c ≠ 0 ∧
      ((L12 = C c * L11 ∧ L22 = C c * L21) ∨
       (L21 = C c * L11 ∧ L22 = C c * L12)) := by
  by_cases h11_1 : L11.totalDegree = 1
  · have hprime := mvPolynomial_prime_of_totalDegree_eq_one h11_1
    have hdvd : L11 ∣ L12 * L21 := ⟨L22, hdet.symm⟩
    rcases hprime.dvd_or_dvd hdvd with h12 | h21
    · obtain ⟨c, hc0, hc12⟩ :=
        mvPolynomial_eq_C_mul_of_dvd_of_totalDegree_le_one h11_1 h12_d h12_0 h12
      refine ⟨c, hc0, Or.inl ⟨hc12, ?_⟩⟩
      apply mul_left_cancel₀ h11_0
      calc L11 * L22 = L12 * L21 := hdet
        _ = (C c * L11) * L21 := by rw [hc12]
        _ = L11 * (C c * L21) := by ring
    · obtain ⟨c, hc0, hc21⟩ :=
        mvPolynomial_eq_C_mul_of_dvd_of_totalDegree_le_one h11_1 h21_d h21_0 h21
      refine ⟨c, hc0, Or.inr ⟨hc21, ?_⟩⟩
      apply mul_left_cancel₀ h11_0
      calc L11 * L22 = L12 * L21 := hdet
        _ = L12 * (C c * L11) := by rw [hc21]
        _ = L11 * (C c * L12) := by ring
  · by_cases h12_1 : L12.totalDegree = 1
    · have hprime := mvPolynomial_prime_of_totalDegree_eq_one h12_1
      have hdvd : L12 ∣ L11 * L22 := ⟨L21, by rw [hdet, mul_comm]⟩
      rcases hprime.dvd_or_dvd hdvd with h11 | h22
      · obtain ⟨c, hc0, hc11⟩ :=
          mvPolynomial_eq_C_mul_of_dvd_of_totalDegree_le_one h12_1 h11_d h11_0 h11
        have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc0
        have hc12 : L12 = C c⁻¹ * L11 := by
          rw [hc11, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
        refine ⟨c⁻¹, hcinv, Or.inl ⟨hc12, ?_⟩⟩
        apply mul_left_cancel₀ h11_0
        calc L11 * L22 = L12 * L21 := hdet
          _ = (C c⁻¹ * L11) * L21 := by rw [hc12]
          _ = L11 * (C c⁻¹ * L21) := by ring
      · obtain ⟨c, hc0, hc22⟩ :=
          mvPolynomial_eq_C_mul_of_dvd_of_totalDegree_le_one h12_1 h22_d h22_0 h22
        refine ⟨c, hc0, Or.inr ⟨?_, hc22⟩⟩
        apply mul_left_cancel₀ h12_0
        calc L12 * L21 = L11 * L22 := hdet.symm
          _ = L11 * (C c * L12) := by rw [hc22]
          _ = L12 * (C c * L11) := by ring
    · have h11_0d : L11.totalDegree = 0 := by omega
      have h12_0d : L12.totalDegree = 0 := by omega
      have h11C : L11 = C (L11.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h11_0d
      have h12C : L12 = C (L12.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h12_0d
      set c1 := L11.coeff 0
      set c2 := L12.coeff 0
      have hc1 : c1 ≠ 0 := fun h => h11_0 (by rw [h11C, h, map_zero])
      have hc2 : c2 ≠ 0 := fun h => h12_0 (by rw [h12C, h, map_zero])
      have hc : c2 * c1⁻¹ ≠ 0 := mul_ne_zero hc2 (inv_ne_zero hc1)
      have hc12 : L12 = C (c2 * c1⁻¹) * L11 := by
        rw [h12C, h11C, ← map_mul, mul_assoc, inv_mul_cancel₀ hc1, mul_one]
      refine ⟨c2 * c1⁻¹, hc, Or.inl ⟨hc12, ?_⟩⟩
      apply mul_left_cancel₀ h11_0
      calc L11 * L22 = L12 * L21 := hdet
        _ = (C (c2 * c1⁻¹) * L11) * L21 := by rw [hc12]
        _ = L11 * (C (c2 * c1⁻¹) * L21) := by ring

/-- Every element in the `K`-span of `{1} ∪ range v` is the evaluation at `v` of a
multivariate polynomial of `totalDegree ≤ 1`. -/
theorem exists_mvPolynomial_totalDegree_le_one_of_mem_span_insert_one
    {σ K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : σ → L) {z : L} (hz : z ∈ Submodule.span K (insert (1 : L) (Set.range v))) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ 1 ∧ MvPolynomial.aeval v P = z := by
  refine Submodule.span_induction (p := fun z _ =>
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ 1 ∧ MvPolynomial.aeval v P = z) ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, rfl⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨X i, by simp [MvPolynomial.totalDegree_X], by simp⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro a b _ _ ⟨Pa, hPa, rfl⟩ ⟨Pb, hPb, rfl⟩
    refine ⟨Pa + Pb, ?_, by simp⟩
    exact (MvPolynomial.totalDegree_add Pa Pb).trans (max_le hPa hPb)
  · rintro c a _ ⟨Pa, hPa, rfl⟩
    refine ⟨C c * Pa, ?_, by simp [Algebra.smul_def]⟩
    calc (C c * Pa).totalDegree
        ≤ (C c).totalDegree + Pa.totalDegree := MvPolynomial.totalDegree_mul (C c) Pa
      _ = 0 + Pa.totalDegree := by simp
      _ ≤ 1 := by omega

private lemma ne_zero_of_linearIndependent_pair
    {K L : Type*} [Field K] [Field L] [Algebra K L] {a b : L}
    (h : LinearIndependent K ![a, b]) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · simpa using h.ne_zero (0 : Fin 2)
  · simpa using h.ne_zero (1 : Fin 2)

private lemma not_smul_eq_of_linearIndependent_pair
    {K L : Type*} [Field K] [Field L] [Algebra K L] {a b : L}
    (h : LinearIndependent K ![a, b]) (c : K) (heq : b = algebraMap K L c * a) : False := by
  have hrel : (c • (![a, b] (0 : Fin 2)) + (-1 : K) • (![a, b] (1 : Fin 2))) = 0 := by
    simp [Algebra.smul_def, heq]
  have hsum : ∑ i : Fin 2, (![c, -1] i) • (![a, b] i) = 0 := by
    simpa [Fin.sum_univ_two] using hrel
  have hcoeff := Fintype.linearIndependent_iff.mp h ![c, -1] hsum (1 : Fin 2)
  simp at hcoeff

/-- `M_UFD4Exp`: General UFD `2 × 2` polynomial determinant obstruction over ANY field `K ⊆ L`
and ANY `AlgebraicIndependent K v`. -/
theorem ufd_two_by_two_four_exponentials_pure_proved
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} (v : ι → L) (hv : AlgebraicIndependent K v)
    (x₁ x₂ y₁ y₂ : L)
    (hx : LinearIndependent K ![x₁, x₂])
    (hy : LinearIndependent K ![y₁, y₂]) :
    ¬ (x₁ * y₁ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₁ * y₂ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₂ * y₁ ∈ Submodule.span K (insert (1 : L) (Set.range v)) ∧
       x₂ * y₂ ∈ Submodule.span K (insert (1 : L) (Set.range v))) := by
  rintro ⟨h11, h12, h21, h22⟩
  obtain ⟨L11, h11_d, h11_e⟩ := exists_mvPolynomial_totalDegree_le_one_of_mem_span_insert_one v h11
  obtain ⟨L12, h12_d, h12_e⟩ := exists_mvPolynomial_totalDegree_le_one_of_mem_span_insert_one v h12
  obtain ⟨L21, h21_d, h21_e⟩ := exists_mvPolynomial_totalDegree_le_one_of_mem_span_insert_one v h21
  obtain ⟨L22, h22_d, h22_e⟩ := exists_mvPolynomial_totalDegree_le_one_of_mem_span_insert_one v h22
  obtain ⟨hx1, hx2⟩ := ne_zero_of_linearIndependent_pair hx
  obtain ⟨hy1, hy2⟩ := ne_zero_of_linearIndependent_pair hy
  have h11_0 : L11 ≠ 0 := fun h => mul_ne_zero hx1 hy1 (by rw [← h11_e, h, map_zero])
  have h12_0 : L12 ≠ 0 := fun h => mul_ne_zero hx1 hy2 (by rw [← h12_e, h, map_zero])
  have h21_0 : L21 ≠ 0 := fun h => mul_ne_zero hx2 hy1 (by rw [← h21_e, h, map_zero])
  have h22_0 : L22 ≠ 0 := fun h => mul_ne_zero hx2 hy2 (by rw [← h22_e, h, map_zero])
  have hdet : L11 * L22 = L12 * L21 := by
    apply hv
    simp only [map_mul, h11_e, h12_e, h21_e, h22_e]
    ring
  obtain ⟨c, _, ⟨hc12, _⟩ | ⟨hc21, _⟩⟩ :=
    ufd_two_by_two_factorization h11_0 h12_0 h21_0 h22_0 h11_d h12_d h21_d h22_d hdet
  · have heval : x₁ * y₂ = x₁ * (algebraMap K L c * y₁) := by
      calc x₁ * y₂ = MvPolynomial.aeval v L12 := h12_e.symm
        _ = MvPolynomial.aeval v (C c * L11) := by rw [hc12]
        _ = algebraMap K L c * (x₁ * y₁) := by simp [h11_e]
        _ = x₁ * (algebraMap K L c * y₁) := by ring
    exact not_smul_eq_of_linearIndependent_pair hy c (mul_left_cancel₀ hx1 heval)
  · have heval : x₂ * y₁ = (algebraMap K L c * x₁) * y₁ := by
      calc x₂ * y₁ = MvPolynomial.aeval v L21 := h21_e.symm
        _ = MvPolynomial.aeval v (C c * L11) := by rw [hc21]
        _ = algebraMap K L c * (x₁ * y₁) := by simp [h11_e]
        _ = (algebraMap K L c * x₁) * y₁ := by ring
    exact not_smul_eq_of_linearIndependent_pair hx c (mul_right_cancel₀ hy1 heval)

/-- Pure-Mathlib finite-support extraction for four elements of a linear span. -/
lemma exists_finset_span_four
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) {a₁ a₂ a₃ a₄ : L}
    (h1 : a₁ ∈ Submodule.span K S) (h2 : a₂ ∈ Submodule.span K S)
    (h3 : a₃ ∈ Submodule.span K S) (h4 : a₄ ∈ Submodule.span K S) :
    ∃ s : Finset L, (s : Set L) ⊆ S ∧
      a₁ ∈ Submodule.span K (s : Set L) ∧
      a₂ ∈ Submodule.span K (s : Set L) ∧
      a₃ ∈ Submodule.span K (s : Set L) ∧
      a₄ ∈ Submodule.span K (s : Set L) := by
  classical
  rcases Submodule.mem_span_finite_of_mem_span h1 with ⟨s1, hs1_sub, hs1⟩
  rcases Submodule.mem_span_finite_of_mem_span h2 with ⟨s2, hs2_sub, hs2⟩
  rcases Submodule.mem_span_finite_of_mem_span h3 with ⟨s3, hs3_sub, hs3⟩
  rcases Submodule.mem_span_finite_of_mem_span h4 with ⟨s4, hs4_sub, hs4⟩
  refine ⟨s1 ∪ s2 ∪ s3 ∪ s4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Set.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact hs1_sub hx
    · exact hs2_sub hx
    · exact hs3_sub hx
    · exact hs4_sub hx
  · exact Submodule.span_mono (by intro x hx; simp [hx]) hs1
  · exact Submodule.span_mono (by intro x hx; simp [hx]) hs2
  · exact Submodule.span_mono (by intro x hx; simp [hx]) hs3
  · exact Submodule.span_mono (by intro x hx; simp [hx]) hs4

/-- Pure-Mathlib finite basis extraction from a finite set `s : Finset L` over a field `K`. -/
lemma exists_fin_linearIndependent_span_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : Finset L) :
    ∃ (d : ℕ) (v : Fin d → L),
      (∀ i, v i ∈ (s : Set L)) ∧
      LinearIndependent K v ∧
      Submodule.span K (s : Set L) = Submodule.span K (Set.range v) := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_lin⟩ := exists_linearIndependent K (s : Set L)
  have hb_fin : b.Finite := s.finite_toSet.subset hb_sub
  let t : Finset L := hb_fin.toFinset
  have ht_eq : (t : Set L) = b := Set.Finite.coe_toFinset hb_fin
  let e : t ≃ Fin t.card := t.equivFin
  refine ⟨t.card, fun i => (e.symm i : L), ?_, ?_, ?_⟩
  · intro i
    exact hb_sub (ht_eq ▸ (e.symm i).2)
  · have ht_lin : LinearIndependent K (fun x : t => (x : L)) := by
      have hcomp : (fun x : t => (x : L)) = ((↑) : b → L) ∘ (fun x : t => ⟨x.1, ht_eq ▸ x.2⟩) := rfl
      rw [hcomp]
      exact hb_lin.comp _ (fun x y hxy => Subtype.ext (congr_arg (fun z : b => (z : L)) hxy))
    exact ht_lin.comp e.symm e.symm.injective
  · rw [← hb_span, ← ht_eq]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2

/-- Ordinary Elliptic Four Exponentials over `k = End⁰(E)` for the full log span `LogE`. -/
theorem corollary_1_6_part2_ordinary_elliptic_4exp_full_proved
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
  rintro ⟨h11, h12, h21, h22⟩
  obtain ⟨s, hs_sub, h11', h12', h21', h22'⟩ := exists_finset_span_four LogE h11 h12 h21 h22
  obtain ⟨d, v, hv_mem, hv_lin, hv_span⟩ := exists_fin_linearIndependent_span_eq (K := k) s
  have hv_alg : AlgebraicIndependent k v := hLogE_indep d v (fun j => hs_sub (hv_mem j)) hv_lin
  have hsub : Submodule.span k (Set.range v) ≤ Submodule.span k (insert (1 : ℂ) (Set.range v)) :=
    Submodule.span_mono (Set.subset_insert _ _)
  rw [hv_span] at h11' h12' h21' h22'
  exact ufd_two_by_two_four_exponentials_pure_proved v hv_alg x₁ x₂ y₁ y₂ hx hy
    ⟨hsub h11', hsub h12', hsub h21', hsub h22'⟩

/-- Strong Split Semi-Elliptic Four Exponentials over `Qbar` for the full span of `1`, `LogE`, `LogGm`. -/
theorem corollary_1_6_part3_strong_elliptic_4exp_full_proved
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
  classical
  rintro ⟨h11, h12, h21, h22⟩
  obtain ⟨s, hs_sub, h11', h12', h21', h22'⟩ :=
    exists_finset_span_four (insert (1 : ℂ) (LogE ∪ LogGm)) h11 h12 h21 h22
  let sE : Finset ℂ := s.filter (fun z => z ∈ LogE)
  let sG : Finset ℂ := s.filter (fun z => z ∈ LogGm)
  obtain ⟨d, v, hv_mem, hv_lin, hv_span⟩ := exists_fin_linearIndependent_span_eq (K := k) sE
  obtain ⟨m, u, hu_mem, hu_lin, hu_span⟩ := exists_fin_linearIndependent_span_eq (K := ℚ) sG
  have hv_LogE : ∀ i, v i ∈ LogE := fun i => (Finset.mem_filter.mp (hv_mem i)).2
  have hu_LogGm : ∀ j, u j ∈ LogGm := fun j => (Finset.mem_filter.mp (hu_mem j)).2
  have hvu : AlgebraicIndependent Qbar (Sum.elim v u) :=
    hLog_indep d m v u hv_LogE hu_LogGm hv_lin hu_lin
  have hs_le : Submodule.span Qbar (s : Set ℂ) ≤
      Submodule.span Qbar (insert (1 : ℂ) (Set.range (Sum.elim v u))) := by
    rw [Submodule.span_le]
    intro z hz
    have hz_in := hs_sub hz
    rcases Set.mem_insert_iff.mp hz_in with rfl | (hzE | hzG)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have hz_sE : z ∈ Submodule.span k (sE : Set ℂ) :=
        Submodule.subset_span (Finset.mem_filter.mpr ⟨hz, hzE⟩)
      rw [hv_span] at hz_sE
      have hspan_le : (Submodule.span k (Set.range v) : Set ℂ) ⊆
          (Submodule.span Qbar (insert (1 : ℂ) (Set.range (Sum.elim v u))) : Set ℂ) := by
        have hsub : Submodule.span k (Set.range v) ≤
            (Submodule.span Qbar (insert (1 : ℂ) (Set.range (Sum.elim v u)))).restrictScalars k := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)
        exact fun y hy => hsub hy
      exact hspan_le hz_sE
    · have hz_sG : z ∈ Submodule.span ℚ (sG : Set ℂ) :=
        Submodule.subset_span (Finset.mem_filter.mpr ⟨hz, hzG⟩)
      rw [hu_span] at hz_sG
      have hspan_le : (Submodule.span ℚ (Set.range u) : Set ℂ) ⊆
          (Submodule.span Qbar (insert (1 : ℂ) (Set.range (Sum.elim v u))) : Set ℂ) := by
        have hsub : Submodule.span ℚ (Set.range u) ≤
            (Submodule.span Qbar (insert (1 : ℂ) (Set.range (Sum.elim v u)))).restrictScalars ℚ := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨Sum.inr j, rfl⟩)
        exact fun y hy => hsub hy
      exact hspan_le hz_sG
  exact ufd_two_by_two_four_exponentials_pure_proved (Sum.elim v u) hvu x₁ x₂ y₁ y₂ hx hy
    ⟨hs_le h11', hs_le h12', hs_le h21', hs_le h22'⟩

/-- Strong Abelian Four Exponentials over `K_P = Qbar(P_0)` for the full span of `1`, `LogA`, `LogGm`. -/
theorem corollary_1_7_strong_abelian_4exp_full_proved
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
  classical
  rintro ⟨h11, h12, h21, h22⟩
  obtain ⟨s, hs_sub, h11', h12', h21', h22'⟩ :=
    exists_finset_span_four (insert (1 : ℂ) (LogA ∪ LogGm)) h11 h12 h21 h22
  let S' : Finset ℂ := s.erase 1
  have hS'_sub : (S' : Set ℂ) ⊆ LogA ∪ LogGm := by
    intro z hz
    have hz' := Finset.mem_erase.mp hz
    rcases Set.mem_insert_iff.mp (hs_sub hz'.2) with rfl | hz_mem
    · exact absurd rfl hz'.1
    · exact hz_mem
  obtain ⟨N, w, hw_alg, hw_span⟩ := hLog_fin_basis S' hS'_sub
  have hs_le : Submodule.span K_P (s : Set ℂ) ≤
      Submodule.span K_P (insert (1 : ℂ) (Set.range w)) := by
    rw [Submodule.span_le]
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      exact Submodule.subset_span (Set.mem_insert _ _)
    · exact hw_span z (Finset.mem_erase.mpr ⟨hz1, hz⟩)
  exact ufd_two_by_two_four_exponentials_pure_proved w hw_alg x₁ x₂ y₁ y₂ hx hy
    ⟨hs_le h11', hs_le h12', hs_le h21', hs_le h22'⟩

end SemiAbelianSchanuel
