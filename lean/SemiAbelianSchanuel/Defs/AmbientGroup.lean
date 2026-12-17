/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Ambient Split Semi-Abelian Group, Pure-Translation Adjoint Action, and Elliptic Period Matrix

Pure-Mathlib definitions for the split ambient algebraic group `M_amb = G ⋉ (V ⊕ K^r)`:
- Group law `(a, b_ab, b_tor) · (a', b'_ab, b'_tor) = (a a', b_ab + a_V b'_ab, b_tor + μ(a) b'_tor)`
  and inverse `(a⁻¹, -a_V⁻¹ b_ab, -μ(a)⁻¹ b_tor)`.
- Pure-translation adjoint action `Ad(a, b_ab, b_tor)(0, v_ab, v_tor) = (0, a_V v_ab, μ(a) v_tor)`.
- Restriction predicate `RestrictsToPureTransAd` for any ambient Lie-algebra equivalence `Ad(u)`
  (allowing the genuine semidirect shear on mixed Lie vectors while pinning the exact action
  on the pure-translation ideal `0 × V × K^r`).
- Elliptic period matrix `P_E = !![ω₁, ω₂; -η₁, -η₂]`.
-/

namespace SemiAbelianSchanuel

/-- Elements of the split ambient group `M_amb = G ⋉ (V ⊕ K^r)`. -/
@[ext]
structure SplitAmbientGroup
    {G : Type*} [Group G]
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (act : G →* (V ≃ₗ[K] V)) (μ : G →* Kˣ) (r : ℕ) where
  pure : G
  ab : V
  tor : Fin r → K

namespace SplitAmbientGroup

variable {G : Type*} [Group G] {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {act : G →* (V ≃ₗ[K] V)} {μ : G →* Kˣ} {r : ℕ}

/-- Group multiplication on `M_amb = G ⋉ (V ⊕ K^r)`. -/
def mul (x y : SplitAmbientGroup act μ r) : SplitAmbientGroup act μ r where
  pure := x.pure * y.pure
  ab := x.ab + act x.pure y.ab
  tor := x.tor + (μ x.pure : K) • y.tor

/-- Identity element `(1, 0, 0)` of `M_amb`. -/
def one : SplitAmbientGroup act μ r where
  pure := 1
  ab := 0
  tor := 0

/-- Explicit inverse `(a⁻¹, -a_V⁻¹ b_ab, -μ(a)⁻¹ b_tor)`. -/
def inv (x : SplitAmbientGroup act μ r) : SplitAmbientGroup act μ r where
  pure := x.pure⁻¹
  ab := -(act x.pure⁻¹ x.ab)
  tor := -(((μ x.pure⁻¹ : Kˣ) : K) • x.tor)

instance : Mul (SplitAmbientGroup act μ r) := ⟨mul⟩
instance : One (SplitAmbientGroup act μ r) := ⟨one⟩
instance : Inv (SplitAmbientGroup act μ r) := ⟨inv⟩

@[simp] lemma mul_pure (x y : SplitAmbientGroup act μ r) : (x * y).pure = x.pure * y.pure := rfl
@[simp] lemma mul_ab (x y : SplitAmbientGroup act μ r) : (x * y).ab = x.ab + act x.pure y.ab := rfl
@[simp] lemma mul_tor (x y : SplitAmbientGroup act μ r) :
    (x * y).tor = x.tor + (μ x.pure : K) • y.tor := rfl
@[simp] lemma one_pure : (1 : SplitAmbientGroup act μ r).pure = 1 := rfl
@[simp] lemma one_ab : (1 : SplitAmbientGroup act μ r).ab = 0 := rfl
@[simp] lemma one_tor : (1 : SplitAmbientGroup act μ r).tor = 0 := rfl
@[simp] lemma inv_pure (x : SplitAmbientGroup act μ r) : x⁻¹.pure = x.pure⁻¹ := rfl
@[simp] lemma inv_ab (x : SplitAmbientGroup act μ r) : x⁻¹.ab = -(act x.pure⁻¹ x.ab) := rfl
@[simp] lemma inv_tor (x : SplitAmbientGroup act μ r) :
    x⁻¹.tor = -(((μ x.pure⁻¹ : Kˣ) : K) • x.tor) := rfl

instance instGroup : Group (SplitAmbientGroup act μ r) where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.pure y.pure z.pure
    · simp only [mul_ab, mul_pure, map_mul, LinearEquiv.mul_apply, map_add, add_assoc]
    · simp only [mul_tor, mul_pure, map_mul, Units.val_mul, smul_add, smul_smul, add_assoc]
  one_mul x := by
    ext
    · exact one_mul x.pure
    · simp only [mul_ab, one_ab, one_pure, map_one, zero_add]; rfl
    · simp only [mul_tor, one_tor, one_pure, map_one, Units.val_one, one_smul, zero_add]
  mul_one x := by
    ext
    · exact mul_one x.pure
    · simp only [mul_ab, one_ab, map_zero, add_zero]
    · simp only [mul_tor, one_tor, smul_zero, add_zero]
  inv_mul_cancel x := by
    ext
    · exact inv_mul_cancel x.pure
    · simp only [mul_ab, inv_ab, inv_pure, one_ab, neg_add_cancel]
    · simp only [mul_tor, inv_tor, inv_pure, one_tor, neg_add_cancel]

end SplitAmbientGroup

/-- Lie algebra `Lie(M_amb, K) = g ⊕ V ⊕ K^r` as a product `K`-vector space. -/
abbrev LieAmbient (gSpace V : Type*) (K : Type*) (r : ℕ) :=
  gSpace × V × (Fin r → K)

/-- Pure-translation embedding `V × K^r ↪ Lie(M_amb, K)` sending `(v_ab, v_tor) ↦ (0, v_ab, v_tor)`. -/
def pureTransIncl {gSpace V K : Type*} [Field K]
    [AddCommGroup gSpace] [Module K gSpace]
    [AddCommGroup V] [Module K V] (r : ℕ) :
    (V × (Fin r → K)) →ₗ[K] LieAmbient gSpace V K r where
  toFun p := (0, p.1, p.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Exact adjoint action on the pure-translation ideal `V × K^r`:
`Ad(a, b_ab, b_tor)(0, v_ab, v_tor) = (0, a_V v_ab, μ(a) v_tor)`. -/
def pureTransAd {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (act : G →* (V ≃ₗ[K] V)) (μ : G →* Kˣ) (r : ℕ)
    (u : SplitAmbientGroup act μ r) :
    (V × (Fin r → K)) ≃ₗ[K] (V × (Fin r → K)) where
  toFun p := (act u.pure p.1, (μ u.pure : K) • p.2)
  invFun p := (act u.pure⁻¹ p.1, ((μ u.pure⁻¹ : Kˣ) : K) • p.2)
  map_add' p q := Prod.ext (map_add _ _ _) (smul_add _ _ _)
  map_smul' c p := Prod.ext (map_smul _ _ _) (smul_comm (μ u.pure : K) c p.2)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · change (act u.pure⁻¹ * act u.pure) p.1 = p.1
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    · simp only [smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
        Units.val_one, one_smul]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change (act u.pure * act u.pure⁻¹) p.1 = p.1
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    · simp only [smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, one_smul]

/-- Predicate characterizing an ambient Lie-algebra equivalence `AdU` (which may carry the
semidirect shear on mixed vectors) whose restriction to pure translations agrees with
`pureTransAd`. -/
def RestrictsToPureTransAd {G K gSpace V : Type*} [Group G] [Field K]
    [AddCommGroup gSpace] [Module K gSpace]
    [AddCommGroup V] [Module K V]
    {act : G →* (V ≃ₗ[K] V)} {μ : G →* Kˣ} {r : ℕ}
    (u : SplitAmbientGroup act μ r)
    (AdU : LieAmbient gSpace V K r ≃ₗ[K] LieAmbient gSpace V K r) : Prop :=
  ∀ p : V × (Fin r → K),
    AdU (pureTransIncl (gSpace := gSpace) r p) =
      pureTransIncl (gSpace := gSpace) r (pureTransAd act μ r u p)

/-- Elliptic period matrix `P_E = !![ω₁, ω₂; -η₁, -η₂]`. -/
def ellipticPeriodMatrix {K : Type*} [Ring K] (ω₁ ω₂ η₁ η₂ : K) : Matrix (Fin 2) (Fin 2) K :=
  !![ω₁, ω₂; -η₁, -η₂]

end SemiAbelianSchanuel
