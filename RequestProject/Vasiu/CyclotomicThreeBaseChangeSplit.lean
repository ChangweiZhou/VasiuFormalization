import Mathlib

/-!
# Base change to `ℚ(ζ₃)` of a `ℚ`-algebra that already contains a cube root of unity

Let `R` be a commutative `ℚ`-algebra containing an element `z` with
`z² + z + 1 = 0`, i.e. a primitive cube root of unity.  This file proves that
the base change of `R` to `ℚ(ζ₃)` splits as a product of two copies of `R`:

* `CyclotomicThreeSplit.Cyc` is `ℚ(ζ₃) = ℚ[X]/(X² + X + 1)`, with distinguished
  root `zeta3` (`phiThree_eq_cyclotomic` identifies the defining polynomial with
  `Polynomial.cyclotomic 3 ℚ`);
* `CyclotomicThreeSplit.splitAlgHom z hz : R ⊗[ℚ] Cyc →ₐ[R] R × R` is the
  `R`-algebra map determined by `ζ₃ ↦ (z, z²)`;
* `CyclotomicThreeSplit.splitEquiv z hz : (R ⊗[ℚ] Cyc) ≃ₐ[R] R × R` is that map,
  proved bijective by an explicit inverse built from the two idempotents
  `firstIdempotent`, `secondIdempotent`;
* `CyclotomicThreeSplit.splitAlgHom_galoisAction` shows that the nontrivial
  element `cycConj` of `Gal(ℚ(ζ₃)/ℚ)`, acting on the second tensor factor,
  corresponds under the splitting to the swap of the two factors of `R × R`.

Geometrically: if `Spec R` is a `ℚ`-scheme on whose coordinate ring a primitive
cube root of unity is already defined, then `Spec R ×_{Spec ℚ} Spec ℚ(ζ₃)` is the
disjoint union of two copies of `Spec R`, the two copies being distinguished by
whether the tautological root of unity of `ℚ(ζ₃)` maps to `z` or to `z²`.

Nothing here is specific to the fine level-three modular base; the application to
that base is in `StandardModularFineLevelThreeCyclotomicSplit.lean`.
-/

open Polynomial TensorProduct

namespace VasiuICM
namespace CyclotomicThreeSplit

noncomputable section

/-- The third cyclotomic polynomial `Φ₃ = X² + X + 1` over `ℚ`. -/
def phiThree : ℚ[X] := X ^ 2 + X + 1

theorem phiThree_monic : phiThree.Monic := by
  unfold phiThree; monicity!

theorem phiThree_natDegree : phiThree.natDegree = 2 := by
  unfold phiThree; compute_degree!

/-- The defining polynomial is the third cyclotomic polynomial. -/
theorem phiThree_eq_cyclotomic : phiThree = cyclotomic 3 ℚ := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [cyclotomic_prime]
  simp only [phiThree, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

/-- The field `ℚ(ζ₃)`, realized as `ℚ[X]/(X² + X + 1)`. -/
abbrev Cyc : Type := AdjoinRoot phiThree

/-- The distinguished primitive cube root of unity of `ℚ(ζ₃)`. -/
def zeta3 : Cyc := AdjoinRoot.root phiThree

theorem zeta3_cyclotomic : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root phiThree
  simpa [phiThree, zeta3] using! h

theorem phiThree_irreducible : Irreducible phiThree := by
  rw [phiThree_eq_cyclotomic]
  exact cyclotomic.irreducible_rat (by norm_num)

instance : Fact (Irreducible phiThree) := ⟨phiThree_irreducible⟩

/-- The `ℚ`-basis `1, ζ₃` of `ℚ(ζ₃)`. -/
def cycBasis : Module.Basis (Fin 2) ℚ Cyc :=
  (AdjoinRoot.powerBasis' phiThree_monic).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, phiThree_natDegree]))

theorem cycBasis_apply (i : Fin 2) : cycBasis i = zeta3 ^ (i : ℕ) := by
  rw [cycBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  simp [AdjoinRoot.powerBasis'_gen, zeta3]

theorem zeta3_pow_three : zeta3 ^ 3 = 1 := by
  linear_combination (zeta3 - 1) * zeta3_cyclotomic

/-- The nontrivial element of `Gal(ℚ(ζ₃)/ℚ)`, as a `ℚ`-algebra map `ζ₃ ↦ ζ₃²`. -/
def cycConjHom : Cyc →ₐ[ℚ] Cyc :=
  AdjoinRoot.liftAlgHom phiThree (Algebra.ofId ℚ Cyc) (zeta3 ^ 2) (by
    have h3 := zeta3_pow_three
    have h4 : zeta3 ^ 4 = zeta3 := by linear_combination zeta3 * h3
    simp [phiThree]
    linear_combination h4 + zeta3_cyclotomic)

@[simp]
theorem cycConjHom_zeta3 : cycConjHom zeta3 = zeta3 ^ 2 := by
  simp [cycConjHom, zeta3]

theorem cycConjHom_comp_self : cycConjHom.comp cycConjHom = AlgHom.id ℚ Cyc := by
  refine AdjoinRoot.algHom_ext ?_
  have h3 := zeta3_pow_three
  show cycConjHom (cycConjHom zeta3) = zeta3
  rw [cycConjHom_zeta3, map_pow, cycConjHom_zeta3]
  linear_combination zeta3 * h3

/-- The nontrivial element of `Gal(ℚ(ζ₃)/ℚ)`. -/
def cycConj : Cyc ≃ₐ[ℚ] Cyc :=
  AlgEquiv.ofAlgHom cycConjHom cycConjHom cycConjHom_comp_self cycConjHom_comp_self

@[simp]
theorem cycConj_zeta3 : cycConj zeta3 = zeta3 ^ 2 := cycConjHom_zeta3

section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The `R`-basis `1 ⊗ 1`, `1 ⊗ ζ₃` of `R ⊗_ℚ ℚ(ζ₃)`. -/
def tensorBasis : Module.Basis (Fin 2) R (R ⊗[ℚ] Cyc) :=
  Algebra.TensorProduct.basis R cycBasis

theorem tensorBasis_apply (i : Fin 2) :
    (tensorBasis (R := R)) i = (1 : R) ⊗ₜ[ℚ] (zeta3 ^ (i : ℕ)) := by
  rw [tensorBasis, Algebra.TensorProduct.basis_apply, cycBasis_apply]

theorem smul_eq_algebraMap_mul (a : R) (x : R ⊗[ℚ] Cyc) :
    a • x = algebraMap R (R ⊗[ℚ] Cyc) a * x := Algebra.smul_def a x

variable (z : R) (hz : z ^ 2 + z + 1 = 0)

omit [Algebra ℚ R] in
include hz in
theorem cube_eq_one : z ^ 3 = 1 := by linear_combination (z - 1) * hz

/-- The inverse of `z - z²`; it exists because `(z - z²)² = -3` and `3` is
invertible in a `ℚ`-algebra. -/
def invDiff : R := (3⁻¹ : ℚ) • (z ^ 2 - z)

include hz in
theorem invDiff_mul : invDiff z * (z - z ^ 2) = 1 := by
  have h3 : ((3 : ℚ)⁻¹ : ℚ) • (3 : R) = 1 := by
    rw [Algebra.smul_def, show (3 : R) = algebraMap ℚ R 3 from (map_ofNat _ 3).symm,
      ← map_mul]
    norm_num
  have hmul : (z ^ 2 - z) * (z - z ^ 2) = 3 := by
    have h3' : z ^ 3 = 1 := cube_eq_one z hz
    linear_combination (-1 : R) * hz + (2 - z) * h3'
  rw [invDiff, smul_mul_assoc, hmul, h3]

include hz in
/-- The `R`-algebra map `R ⊗_ℚ ℚ(ζ₃) → R × R` determined by `ζ₃ ↦ (z, z²)`. -/
def splitAlgHom : (R ⊗[ℚ] Cyc) →ₐ[R] R × R :=
  Algebra.TensorProduct.lift (Algebra.ofId R (R × R))
    (AdjoinRoot.liftAlgHom phiThree (Algebra.ofId ℚ (R × R)) (z, z ^ 2) (by
      have h4 : z ^ 4 = z := by
        have h3 := cube_eq_one z hz
        linear_combination z * h3
      simp [phiThree, Prod.ext_iff]
      exact ⟨by linear_combination hz, by linear_combination h4 + hz⟩))
    (fun _ _ => Commute.all _ _)

include hz in
theorem splitAlgHom_tmul_zeta : (splitAlgHom z hz) ((1 : R) ⊗ₜ[ℚ] zeta3) = (z, z ^ 2) := by
  simp [splitAlgHom, zeta3]

include hz in
theorem splitAlgHom_algebraMap (a : R) :
    (splitAlgHom z hz) (algebraMap R (R ⊗[ℚ] Cyc) a) = (a, a) := by
  simp [splitAlgHom, Algebra.ofId_apply]

/-- The idempotent cutting out the factor on which `ζ₃` becomes `z`. -/
def firstIdempotent : R ⊗[ℚ] Cyc :=
  algebraMap R _ (invDiff z) * ((1 : R) ⊗ₜ[ℚ] zeta3 - algebraMap R _ (z ^ 2))

/-- The idempotent cutting out the factor on which `ζ₃` becomes `z²`. -/
def secondIdempotent : R ⊗[ℚ] Cyc :=
  algebraMap R _ (-invDiff z) * ((1 : R) ⊗ₜ[ℚ] zeta3 - algebraMap R _ z)

include hz in
theorem splitAlgHom_firstIdempotent :
    (splitAlgHom z hz) (firstIdempotent z) = (1, 0) := by
  have hw := invDiff_mul z hz
  rw [firstIdempotent, map_mul, map_sub, splitAlgHom_algebraMap, splitAlgHom_algebraMap,
    splitAlgHom_tmul_zeta, Prod.ext_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub]
  exact ⟨hw, by ring⟩

include hz in
theorem splitAlgHom_secondIdempotent :
    (splitAlgHom z hz) (secondIdempotent z) = (0, 1) := by
  have hw := invDiff_mul z hz
  rw [secondIdempotent, map_mul, map_sub, splitAlgHom_algebraMap, splitAlgHom_algebraMap,
    splitAlgHom_tmul_zeta, Prod.ext_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by ring, by linear_combination hw⟩

include hz in
theorem idempotents_add : firstIdempotent z + secondIdempotent z = 1 := by
  have hw := invDiff_mul z hz
  have h : firstIdempotent z + secondIdempotent z
      = algebraMap R (R ⊗[ℚ] Cyc) (invDiff z * (z - z ^ 2)) := by
    rw [firstIdempotent, secondIdempotent, map_mul, map_sub, map_neg]
    ring
  rw [h, hw, map_one]

include hz in
theorem idempotents_smul_combination :
    z • firstIdempotent z + z ^ 2 • secondIdempotent z = (1 : R) ⊗ₜ[ℚ] zeta3 := by
  have hw := invDiff_mul z hz
  have key : z • firstIdempotent z + z ^ 2 • secondIdempotent z
      = ((1 : R) ⊗ₜ[ℚ] zeta3) * algebraMap R (R ⊗[ℚ] Cyc) (invDiff z * (z - z ^ 2)) := by
    rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]
    simp only [firstIdempotent, secondIdempotent, map_mul, map_sub, map_neg]
    ring
  rw [key, hw, map_one, mul_one]

/-- The `R`-linear inverse of `splitAlgHom`. -/
def splitInv : (R × R) →ₗ[R] R ⊗[ℚ] Cyc :=
  (Module.Basis.finTwoProd R).constr R ![firstIdempotent z, secondIdempotent z]

theorem splitInv_apply (a b : R) :
    splitInv z (a, b) = a • firstIdempotent z + b • secondIdempotent z := by
  have hab : ((a, b) : R × R) = a • (Module.Basis.finTwoProd R) 0
      + b • (Module.Basis.finTwoProd R) 1 := by
    simp [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  rw [hab, map_add, map_smul, map_smul, splitInv, Module.Basis.constr_basis,
    Module.Basis.constr_basis]
  simp

include hz in
theorem splitAlgHom_comp_splitInv :
    (splitAlgHom z hz).toLinearMap ∘ₗ splitInv z = LinearMap.id := by
  refine (Module.Basis.finTwoProd R).ext fun i => ?_
  fin_cases i <;>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] <;>
    rw [splitInv_apply] <;>
    simp [splitAlgHom_firstIdempotent z hz, splitAlgHom_secondIdempotent z hz]

include hz in
theorem splitInv_comp_splitAlgHom :
    splitInv z ∘ₗ (splitAlgHom z hz).toLinearMap = LinearMap.id := by
  refine (tensorBasis (R := R)).ext fun i => ?_
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases hi with h | h <;>
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      tensorBasis_apply, h]
  · rw [pow_zero]
    have h1 : (1 : R) ⊗ₜ[ℚ] (1 : Cyc) = (1 : R ⊗[ℚ] Cyc) := rfl
    have h2 : (splitAlgHom z hz).toLinearMap (1 : R ⊗[ℚ] Cyc) = ((1 : R), (1 : R)) := by
      rw [AlgHom.toLinearMap_apply, map_one]
      rfl
    rw [h1, h2, splitInv_apply, one_smul, one_smul, idempotents_add z hz]
  · rw [pow_one]
    simp only [AlgHom.toLinearMap_apply, splitAlgHom_tmul_zeta]
    rw [splitInv_apply, idempotents_smul_combination z hz]

include hz in
theorem splitAlgHom_bijective : Function.Bijective (splitAlgHom z hz) := by
  constructor
  · intro x y hxy
    have hx : (splitInv z ∘ₗ (splitAlgHom z hz).toLinearMap) x
        = (splitInv z ∘ₗ (splitAlgHom z hz).toLinearMap) y := congrArg (splitInv z) hxy
    rw [splitInv_comp_splitAlgHom z hz] at hx
    simpa using! hx
  · intro p
    refine ⟨splitInv z p, ?_⟩
    have h := congrArg (fun f => f p) (splitAlgHom_comp_splitInv z hz)
    simpa using! h

include hz in
/-- **Splitting after base change to `ℚ(ζ₃)`.**  If a commutative `ℚ`-algebra `R`
contains a primitive cube root of unity `z`, then `R ⊗_ℚ ℚ(ζ₃) ≅ R × R` as
`R`-algebras. -/
def splitEquiv : (R ⊗[ℚ] Cyc) ≃ₐ[R] R × R :=
  AlgEquiv.ofBijective (splitAlgHom z hz) (splitAlgHom_bijective z hz)

include hz in
@[simp]
theorem splitEquiv_tmul_zeta : splitEquiv z hz ((1 : R) ⊗ₜ[ℚ] zeta3) = (z, z ^ 2) :=
  splitAlgHom_tmul_zeta z hz

include hz in
theorem firstIdempotent_isIdempotentElem : IsIdempotentElem (firstIdempotent z) := by
  refine (splitAlgHom_bijective z hz).1 ?_
  rw [map_mul, splitAlgHom_firstIdempotent z hz]
  exact Prod.ext (by simp) (by simp)

include hz in
theorem secondIdempotent_isIdempotentElem : IsIdempotentElem (secondIdempotent z) := by
  refine (splitAlgHom_bijective z hz).1 ?_
  rw [map_mul, splitAlgHom_secondIdempotent z hz]
  exact Prod.ext (by simp) (by simp)

include hz in
theorem firstIdempotent_ne_zero [Nontrivial R] : firstIdempotent z ≠ 0 := by
  intro h
  have h0 : (splitAlgHom z hz) (firstIdempotent z) = 0 := by rw [h, map_zero]
  rw [splitAlgHom_firstIdempotent z hz] at h0
  exact one_ne_zero (congrArg Prod.fst h0)

include hz in
theorem firstIdempotent_ne_one [Nontrivial R] : firstIdempotent z ≠ 1 := by
  intro h
  have h1 : (splitAlgHom z hz) (firstIdempotent z) = 1 := by rw [h, map_one]
  rw [splitAlgHom_firstIdempotent z hz] at h1
  exact zero_ne_one (congrArg Prod.snd h1)

include hz in
/-- The base change `R ⊗_ℚ ℚ(ζ₃)` carries a nontrivial idempotent, so `Spec` of it
is disconnected. -/
theorem exists_nontrivial_idempotent [Nontrivial R] :
    ∃ e : R ⊗[ℚ] Cyc, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
  ⟨firstIdempotent z, firstIdempotent_isIdempotentElem z hz, firstIdempotent_ne_zero z hz,
    firstIdempotent_ne_one z hz⟩

/-- The Galois involution of `ℚ(ζ₃)` acting on the base change `R ⊗_ℚ ℚ(ζ₃)`. -/
def galoisAction : (R ⊗[ℚ] Cyc) ≃ₐ[R] (R ⊗[ℚ] Cyc) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) cycConj

@[simp]
theorem galoisAction_tmul (a : R) (x : Cyc) :
    galoisAction (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] cycConj x := rfl

/-- Swapping the two factors of `R × R`, as an `R`-linear map. -/
def swapMap : (R × R) →ₗ[R] R × R :=
  LinearMap.prod (LinearMap.snd R R R) (LinearMap.fst R R R)

omit [Algebra ℚ R] in
@[simp]
theorem swapMap_apply (p : R × R) : swapMap p = Prod.swap p := rfl

include hz in
/-- **The Galois involution of `ℚ(ζ₃)` exchanges the two components** of the
split base change: `splitAlgHom` intertwines the action of the nontrivial element
of `Gal(ℚ(ζ₃)/ℚ)` with the swap of the two factors of `R × R`. -/
theorem splitAlgHom_galoisAction (x : R ⊗[ℚ] Cyc) :
    splitAlgHom z hz (galoisAction x) = Prod.swap (splitAlgHom z hz x) := by
  have h4 : z ^ 4 = z := by
    have h3 := cube_eq_one z hz
    linear_combination z * h3
  have key : (splitAlgHom z hz).toLinearMap ∘ₗ (galoisAction (R := R)).toLinearMap
      = swapMap ∘ₗ (splitAlgHom z hz).toLinearMap := by
    refine (tensorBasis (R := R)).ext fun i => ?_
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi with h | h <;>
      simp only [LinearMap.coe_comp, Function.comp_apply, tensorBasis_apply, h]
    · rw [pow_zero]
      have h1 : (1 : R) ⊗ₜ[ℚ] (1 : Cyc) = (1 : R ⊗[ℚ] Cyc) := rfl
      simp only [AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply, h1, map_one,
        swapMap_apply]
      rfl
    · rw [pow_one]
      have hz2 : galoisAction ((1 : R) ⊗ₜ[ℚ] zeta3) = (1 : R) ⊗ₜ[ℚ] (zeta3 ^ 2) := by
        rw [galoisAction_tmul, cycConj_zeta3]
      have hsq : (1 : R) ⊗ₜ[ℚ] (zeta3 ^ 2) = ((1 : R) ⊗ₜ[ℚ] zeta3) ^ 2 := by
        rw [pow_two, pow_two, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply, hz2, hsq,
        map_pow, splitAlgHom_tmul_zeta, swapMap_apply, Prod.swap_prod_mk,
        Prod.pow_mk, Prod.ext_iff]
      exact ⟨trivial, by linear_combination h4⟩
  have := congrArg (fun f : (R ⊗[ℚ] Cyc) →ₗ[R] (R × R) => f x) key
  simpa using! this

end

end

end CyclotomicThreeSplit
end VasiuICM
