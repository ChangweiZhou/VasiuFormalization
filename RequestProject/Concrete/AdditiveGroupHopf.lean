import RequestProject.Concrete.AffineGroupHopf
import Mathlib.Algebra.Polynomial.AlgebraMap

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The represented additive group

This file constructs the Hopf algebra `k[T]` of the additive group directly.
Its comultiplication sends `T` to `T ⊗ 1 + 1 ⊗ T`, its counit sends `T`
to zero, and its antipode sends `T` to `-T`.
-/

namespace VasiuICM

universe u

namespace AdditiveGroupCoordinate

open scoped TensorProduct

variable (k : Type u) [CommRing k]

local notation "C" => Polynomial k

/-- The primitive comultiplication on the coordinate of the affine line. -/
noncomputable def comulAlgHom : C →ₐ[k] C ⊗[k] C :=
  Polynomial.aeval
    ((Polynomial.X : C) ⊗ₜ[k] (1 : C) +
      (1 : C) ⊗ₜ[k] (Polynomial.X : C))

/-- Evaluation at zero, the identity section of the additive group. -/
noncomputable def counitAlgHom : C →ₐ[k] k :=
  Polynomial.aeval 0

/-- Substitution `T ↦ -T`, representing additive inversion. -/
noncomputable def antipodeAlgHom : C →ₐ[k] C :=
  Polynomial.aeval (-Polynomial.X)

@[simp]
theorem comulAlgHom_X :
    comulAlgHom k Polynomial.X =
      Polynomial.X ⊗ₜ[k] (1 : C) + (1 : C) ⊗ₜ[k] Polynomial.X := by
  simp [comulAlgHom]

@[simp]
theorem counitAlgHom_X : counitAlgHom k Polynomial.X = 0 := by
  simp [counitAlgHom]

@[simp]
theorem antipodeAlgHom_X : antipodeAlgHom k Polynomial.X = -Polynomial.X := by
  simp [antipodeAlgHom]

/-- Coassociativity is associativity of addition on the primitive generator. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc k k k C C C).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulAlgHom k) (AlgHom.id k C)).comp
          (comulAlgHom k)) =
      (Algebra.TensorProduct.map (AlgHom.id k C) (comulAlgHom k)).comp
        (comulAlgHom k) := by
  apply Polynomial.algHom_ext
  simp [comulAlgHom]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
  abel

/-- Zero is a left identity for addition. -/
theorem comul_counit_left :
    (Algebra.TensorProduct.map (counitAlgHom k) (AlgHom.id k C)).comp
        (comulAlgHom k) =
      (Algebra.TensorProduct.lid k C).symm := by
  apply Polynomial.algHom_ext
  simp [comulAlgHom, counitAlgHom]

/-- Zero is a right identity for addition. -/
theorem comul_counit_right :
    (Algebra.TensorProduct.map (AlgHom.id k C) (counitAlgHom k)).comp
        (comulAlgHom k) =
      (Algebra.TensorProduct.rid k k C).symm := by
  apply Polynomial.algHom_ext
  simp [comulAlgHom, counitAlgHom]

/-- The bialgebra structure on `k[T]` representing addition. -/
noncomputable def bialgebra : Bialgebra k C :=
  Bialgebra.ofAlgHom (comulAlgHom k) (counitAlgHom k)
    (comul_coassoc k) (comul_counit_left k) (comul_counit_right k)

/-- The convolution of inversion with the identity. -/
noncomputable def antipodeMulIdentityAlgHom : C →ₐ[k] C :=
  (Algebra.TensorProduct.lmul' k).comp
    ((Algebra.TensorProduct.map (antipodeAlgHom k) (AlgHom.id k C)).comp
      (comulAlgHom k))

/-- The convolution of the identity with inversion. -/
noncomputable def identityMulAntipodeAlgHom : C →ₐ[k] C :=
  (Algebra.TensorProduct.lmul' k).comp
    ((Algebra.TensorProduct.map (AlgHom.id k C) (antipodeAlgHom k)).comp
      (comulAlgHom k))

/-- The unit followed by evaluation at zero. -/
noncomputable def unitCounitAlgHom : C →ₐ[k] C :=
  (Algebra.algHom k k C).comp (counitAlgHom k)

theorem antipode_mul_identity :
    antipodeMulIdentityAlgHom k = unitCounitAlgHom k := by
  apply Polynomial.algHom_ext
  simp [antipodeMulIdentityAlgHom, unitCounitAlgHom, comulAlgHom,
    antipodeAlgHom, counitAlgHom]

theorem identity_mul_antipode :
    identityMulAntipodeAlgHom k = unitCounitAlgHom k := by
  apply Polynomial.algHom_ext
  simp [identityMulAntipodeAlgHom, unitCounitAlgHom, comulAlgHom,
    antipodeAlgHom, counitAlgHom]

/-- The Hopf algebra structure on `k[T]` representing the additive group. -/
noncomputable def hopfAlgebra : HopfAlgebra k C := by
  letI : Bialgebra k C := bialgebra k
  exact
    { antipode := (antipodeAlgHom k).toLinearMap
      mul_antipode_rTensor_comul := by
        change (antipodeMulIdentityAlgHom k).toLinearMap =
          (unitCounitAlgHom k).toLinearMap
        exact congrArg AlgHom.toLinearMap (antipode_mul_identity k)
      mul_antipode_lTensor_comul := by
        change (identityMulAntipodeAlgHom k).toLinearMap =
          (unitCounitAlgHom k).toLinearMap
        exact congrArg AlgHom.toLinearMap (identity_mul_antipode k) }

set_option backward.isDefEq.respectTransparency false in
/-- **The represented additive group `𝔾ₐ` over `k`.** -/
noncomputable def affineGroup : AffineGroupHopf.{u, u} k where
  Coord := C
  hopfCoord := hopfAlgebra k
  finiteTypeCoord := inferInstance

end AdditiveGroupCoordinate

end VasiuICM
