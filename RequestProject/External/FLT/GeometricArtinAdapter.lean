import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Arithmetic-to-geometric Artin convention

The FLT donor's finite-abelian idelic reciprocity theorem uses arithmetic
Frobenius.  Va3 section 2.7 and the Milne canonical-model formula used by this
project require geometric Frobenius.  For a commutative Galois group, pointwise
inversion converts one convention to the other without changing the kernel or
surjectivity.

This module is standalone project code. It neither imports the donor tree nor
asserts existence of an Artin map.
-/

namespace VasiuICM.FLT

variable {A G : Type*} [Group A] [CommGroup G]

/-- Convert an arithmetic reciprocity homomorphism to the geometric convention
by pointwise inversion. -/
def geometricReciprocity (r : A →* G) : A →* G where
  toFun a := (r a)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

@[simp] theorem geometricReciprocity_apply (r : A →* G) (a : A) :
    geometricReciprocity r a = (r a)⁻¹ := rfl

/-- Convention inversion does not change the reciprocity kernel. -/
theorem geometricReciprocity_ker (r : A →* G) :
    (geometricReciprocity r).ker = r.ker := by
  ext a
  simp

/-- Convention inversion preserves surjectivity. -/
theorem geometricReciprocity_surjective (r : A →* G)
    (hr : Function.Surjective r) :
    Function.Surjective (geometricReciprocity r) := by
  intro g
  obtain ⟨a, ha⟩ := hr g⁻¹
  refine ⟨a, ?_⟩
  simp [ha]

/-- An arithmetic Frobenius value becomes its geometric inverse. -/
theorem geometricReciprocity_eq_inv_of_eq
    (r : A →* G) (a : A) (frob : G) (h : r a = frob) :
    geometricReciprocity r a = frob⁻¹ := by
  simp [h]

end VasiuICM.FLT
