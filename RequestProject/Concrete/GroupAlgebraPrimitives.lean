import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ext

/-!
# Primitive elements, and their absence from group algebras

This file supplies the elementary Hopf-algebra input needed to *separate*
reductive from non-reductive represented affine groups (work package P2A of
`docs/VASIU_FULL_FORMALIZATION_ROADMAP.md`).

An element `a` of a `k`-bialgebra is **primitive** when `Δ a = a ⊗ 1 + 1 ⊗ a`;
geometrically, the corresponding function on the represented group scheme is
additive.  Two facts are proved:

* `VasiuICM.IsPrimitiveElt.map` — a bialgebra homomorphism sends primitive
  elements to primitive elements, and `VasiuICM.IsPrimitiveElt.counit_eq_zero`
  — a primitive element lies in the augmentation ideal;
* `VasiuICM.MonoidAlgebra.primitive_eq_zero` — **a group algebra has no nonzero
  primitive element**, over an arbitrary commutative base ring.

The second statement is the algebraic form of "a torus contains no copy of the
additive group": it is what makes the split-torus datum of
`RequestProject/Concrete/ReductiveGroupScheme.lean` unsatisfiable for `𝔾ₐ`, and
hence what gives the reductivity predicate its negative witness.
-/

namespace VasiuICM

universe u v w

open TensorProduct

/-! ## Primitive elements of a bialgebra -/

/-- **An element of a bialgebra is primitive** when `Δ a = a ⊗ 1 + 1 ⊗ a`.
For the coordinate algebra of an affine group this says that the associated
function is a homomorphism to the additive group. -/
def IsPrimitiveElt (k : Type u) {A : Type v} [CommSemiring k] [Semiring A]
    [Bialgebra k A] (a : A) : Prop :=
  Coalgebra.comul (R := k) a = a ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] a

namespace IsPrimitiveElt

variable {k : Type u} {A : Type v} {B : Type w} [CommSemiring k] [Semiring A] [Semiring B]
  [Bialgebra k A] [Bialgebra k B]

theorem zero : IsPrimitiveElt k (0 : A) := by
  simp [IsPrimitiveElt]

/-- **A primitive element lies in the augmentation ideal.**  Applying
`ε ⊗ ε` to `Δ a = a ⊗ 1 + 1 ⊗ a` gives `ε a = 2 ε a`.

The base is a commutative *ring* here: over a base semiring the conclusion is
false, since `x + x = x` no longer forces `x = 0` (take `k` the Boolean
semiring and `A = k`, where `1` is primitive with counit `1`). -/
theorem counit_eq_zero {k : Type u} {A : Type v} [CommRing k] [Semiring A]
    [Bialgebra k A] {a : A} (ha : IsPrimitiveElt k a) :
    Coalgebra.counit (R := k) a = 0 := by
  have h := Coalgebra.rTensor_counit_comul (R := k) a
  rw [ha] at h
  simp only [map_add, LinearMap.rTensor_tmul, Bialgebra.counit_one] at h
  have h4 := congrArg (fun z => Coalgebra.counit (R := k) ((TensorProduct.lid k A) z)) h
  simp only [map_add, TensorProduct.lid_tmul, map_smul, smul_eq_mul, one_smul,
    Bialgebra.counit_one, mul_one] at h4
  linear_combination h4

/-- **A bialgebra homomorphism preserves primitivity.** -/
theorem map {a : A} (ha : IsPrimitiveElt k a) (f : A →ₐc[k] B) :
    IsPrimitiveElt k (f a) := by
  have hcomul : Coalgebra.comul (R := k) (f a)
      = (TensorProduct.map (f : A →ₗ[k] B) (f : A →ₗ[k] B)) (Coalgebra.comul (R := k) a) := by
    simp
  show Coalgebra.comul (R := k) (f a) = _
  rw [hcomul, ha]
  simp

end IsPrimitiveElt

/-! ## Group algebras have no nonzero primitive element -/

namespace MonoidAlgebraPrimitive

variable (k : Type u) (G : Type v) [CommRing k] [Group G]

/-- The coefficient pairing `(f, g) ↦ f(x) · g(y)` on a tensor square of a group
algebra, used to compare coefficients of `Δ f` with those of
`f ⊗ 1 + 1 ⊗ f`. -/
noncomputable def coeffPairing (x y : G) :
    (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ
    -- Mathlib v4.34: `MonoidAlgebra` is its own structure; read coefficients through `coeff`.
    TensorProduct.map (Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
      (Finsupp.lapply y ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

omit [Group G] in
@[simp]
theorem coeffPairing_tmul (x y : G) (a b : MonoidAlgebra k G) :
    coeffPairing k G x y (a ⊗ₜ b) = a.coeff x * b.coeff y := by
  first | rfl | simp [coeffPairing, Finsupp.lapply]

omit [Group G] in
theorem comul_single (m : G) (a : k) :
    Coalgebra.comul (R := k) (MonoidAlgebra.single m a)
      = (MonoidAlgebra.single m (1 : k) : MonoidAlgebra k G) ⊗ₜ[k]
          (MonoidAlgebra.single m a : MonoidAlgebra k G) := by
  rw [MonoidAlgebra.comul_single]
  simp [CommSemiring.comul_apply, MonoidAlgebra.lsingle_apply]

omit [Group G] in
theorem coeffPairing_comul_self (x : G) (f : MonoidAlgebra k G) :
    coeffPairing k G x x (Coalgebra.comul (R := k) f) = f.coeff x := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single m a =>
      rw [comul_single, coeffPairing_tmul]
      by_cases hm : x = m
      · subst hm; simp [MonoidAlgebra.coeff_single]
      · simp [hm, MonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [Group G] in
theorem coeffPairing_comul_of_ne {x y : G} (hxy : x ≠ y) (f : MonoidAlgebra k G) :
    coeffPairing k G x y (Coalgebra.comul (R := k) f) = 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | single m a =>
      rw [comul_single, coeffPairing_tmul]
      by_cases hm : x = m
      · subst hm; simp [Ne.symm hxy, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      · simp [hm, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **A group algebra has no nonzero primitive element.**

Comparing the coefficient of `x ⊗ x` on both sides of
`Δ f = f ⊗ 1 + 1 ⊗ f` gives `f x = 0` for `x ≠ 1` and `f 1 = 2 f 1` for
`x = 1`.  Geometrically: a torus admits no nonconstant additive function, so it
contains no copy of `𝔾ₐ`. -/
theorem primitive_eq_zero (f : MonoidAlgebra k G) (hf : IsPrimitiveElt k f) : f = 0 := by
  have hf' : Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : MonoidAlgebra k G)
      + (1 : MonoidAlgebra k G) ⊗ₜ[k] f := hf
  have hone : (1 : MonoidAlgebra k G) = MonoidAlgebra.single (1 : G) (1 : k) := rfl
  apply MonoidAlgebra.coeff_injective
  ext x
  by_cases hx : x = 1
  · subst hx
    have h := coeffPairing_comul_self k G (1 : G) f
    rw [hf'] at h
    simp [hone] at h
    simpa using! h
  · have h := coeffPairing_comul_of_ne k G (x := x) (y := (1 : G)) hx f
    rw [hf'] at h
    simp [hone, hx] at h
    simpa using! h

end MonoidAlgebraPrimitive

/-! ## Additive group algebras have no nonzero primitive element

Mathlib v4.34 makes `MonoidAlgebra` and `AddMonoidAlgebra` separate structures, so
`LaurentPolynomial k = k[ℤ]` is no longer definitionally `MonoidAlgebra k (Multiplicative ℤ)`.
This section repeats the argument above for `AddMonoidAlgebra`. -/

namespace AddMonoidAlgebraPrimitive

variable (k : Type u) (G : Type v) [CommRing k] [AddGroup G]

/-- The coefficient pairing `(f, g) ↦ f(x) · g(y)` on a tensor square of an
additive group algebra. -/
noncomputable def coeffPairing (x y : G) :
    (AddMonoidAlgebra k G ⊗[k] AddMonoidAlgebra k G) →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map (Finsupp.lapply x ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)
      (Finsupp.lapply y ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)

omit [AddGroup G] in
@[simp]
theorem coeffPairing_tmul (x y : G) (a b : AddMonoidAlgebra k G) :
    coeffPairing k G x y (a ⊗ₜ b) = a.coeff x * b.coeff y := by
  first | rfl | simp [coeffPairing, Finsupp.lapply]

omit [AddGroup G] in
theorem comul_single (m : G) (a : k) :
    Coalgebra.comul (R := k) (AddMonoidAlgebra.single m a)
      = (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k G) ⊗ₜ[k]
          (AddMonoidAlgebra.single m a : AddMonoidAlgebra k G) := by
  rw [AddMonoidAlgebra.comul_single]
  simp [CommSemiring.comul_apply, AddMonoidAlgebra.lsingle_apply]

omit [AddGroup G] in
theorem coeffPairing_comul_self (x : G) (f : AddMonoidAlgebra k G) :
    coeffPairing k G x x (Coalgebra.comul (R := k) f) = f.coeff x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single m a =>
      rw [comul_single, coeffPairing_tmul]
      by_cases hm : x = m
      · subst hm; simp [AddMonoidAlgebra.coeff_single]
      · simp [hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [AddGroup G] in
theorem coeffPairing_comul_of_ne {x y : G} (hxy : x ≠ y) (f : AddMonoidAlgebra k G) :
    coeffPairing k G x y (Coalgebra.comul (R := k) f) = 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | single m a =>
      rw [comul_single, coeffPairing_tmul]
      by_cases hm : x = m
      · subst hm; simp [Ne.symm hxy, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      · simp [hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **An additive group algebra has no nonzero primitive element.** -/
theorem primitive_eq_zero (f : AddMonoidAlgebra k G) (hf : IsPrimitiveElt k f) : f = 0 := by
  have hf' : Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : AddMonoidAlgebra k G)
      + (1 : AddMonoidAlgebra k G) ⊗ₜ[k] f := hf
  have hone : (1 : AddMonoidAlgebra k G) = AddMonoidAlgebra.single (0 : G) (1 : k) := rfl
  apply AddMonoidAlgebra.coeff_injective
  ext x
  by_cases hx : x = 0
  · subst hx
    have h := coeffPairing_comul_self k G (0 : G) f
    rw [hf'] at h
    simp [hone] at h
    simpa using! h
  · have h := coeffPairing_comul_of_ne k G (x := x) (y := (0 : G)) hx f
    rw [hf'] at h
    simp [hone, hx] at h
    simpa using! h

end AddMonoidAlgebraPrimitive

end VasiuICM

#print axioms VasiuICM.IsPrimitiveElt.counit_eq_zero
#print axioms VasiuICM.IsPrimitiveElt.map
#print axioms VasiuICM.MonoidAlgebraPrimitive.primitive_eq_zero
#print axioms VasiuICM.AddMonoidAlgebraPrimitive.primitive_eq_zero
