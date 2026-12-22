import RequestProject.Vasiu.AdjointInvariantCoordinateArithmetic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Every actual complex-valued point of the invariant ring extends to the
original cover ring. The extension is explicit after choosing a square root
of the image of C-square; no geometric quotient assumption is used. -/
noncomputable section
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
local instance nativeLiftAffineSelfModule : Module AffineRing AffineRing := Semiring.toModule
local instance nativeLiftAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativeLiftAffineSelfModule.toDistribMulAction

def complexPointLift (f : adjointSubalgebra →ₐ[ℚ] ℂ) (z : ℂ)
    (hz : z^2 = f invariantCSquare) : CoordinateRing →ₐ[ℚ] ℂ where
  toFun x := f (invariantCoordinate x) + z * f (antiInvariantCoordinate x)
  map_zero' := by
    have h : invariantCoordinate (0 : CoordinateRing) = 0 ∧ antiInvariantCoordinate (0 : CoordinateRing) = 0 := by
      simpa only [Subalgebra.coe_zero] using! invariant_coordinates_of_invariant (0 : adjointSubalgebra)
    change f (invariantCoordinate (0 : CoordinateRing)) + z*f (antiInvariantCoordinate 0) = 0
    rw [h.1,h.2,map_zero,mul_zero,add_zero]
  map_one' := by
    have h : invariantCoordinate (1 : CoordinateRing) = 1 ∧ antiInvariantCoordinate (1 : CoordinateRing) = 0 := by
      simpa only [Subalgebra.coe_one] using! invariant_coordinates_of_invariant (1 : adjointSubalgebra)
    change f (invariantCoordinate (1 : CoordinateRing)) + z*f (antiInvariantCoordinate 1) = 1
    rw [h.1,h.2,map_one,map_zero,mul_zero,add_zero]
  map_add' x y := by
    rw [(invariant_coordinates_add x y).1,(invariant_coordinates_add x y).2,map_add,map_add]
    ring
  map_mul' x y := by
    rw [(invariant_coordinates_mul x y).1,(invariant_coordinates_mul x y).2]
    simp only [map_add,map_mul]
    rw [← hz]
    ring
  commutes' q := by
    have h := invariant_coordinates_of_invariant (algebraMap ℚ adjointSubalgebra q)
    change f (invariantCoordinate ((algebraMap ℚ adjointSubalgebra q : adjointSubalgebra) : CoordinateRing)) +
      z*f (antiInvariantCoordinate ((algebraMap ℚ adjointSubalgebra q : adjointSubalgebra) : CoordinateRing)) = _
    rw [h.1,h.2,f.commutes,map_zero,mul_zero,add_zero]

theorem complexPointLift_restrict (f : adjointSubalgebra →ₐ[ℚ] ℂ) (z : ℂ)
    (hz : z^2 = f invariantCSquare) : complexPointRestriction (complexPointLift f z hz) = f := by
  apply AlgHom.ext
  intro a
  change f (invariantCoordinate (a : CoordinateRing)) + z*f (antiInvariantCoordinate (a : CoordinateRing)) = f a
  rw [(invariant_coordinates_of_invariant a).1,(invariant_coordinates_of_invariant a).2,map_zero,mul_zero,add_zero]

theorem complexPointRestriction_surjective : Function.Surjective complexPointRestriction := by
  intro f
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f invariantCSquare) (by decide : 0 < 2)
  exact ⟨complexPointLift f z hz,complexPointLift_restrict f z hz⟩

end VasiuICM.StandardModularAdjointGenericObject
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexPointLift
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexPointLift_restrict
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexPointRestriction_surjective
