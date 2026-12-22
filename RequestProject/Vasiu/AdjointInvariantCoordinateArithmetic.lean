import RequestProject.Vasiu.AdjointInvariantCoordinates

/-! Arithmetic of the exact two invariant coordinates. These identities
supply the ring-map laws for a chosen square root of the actual C-square. -/
noncomputable section
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
local instance nativeArithmeticAffineSelfModule : Module AffineRing AffineRing := Semiring.toModule
local instance nativeArithmeticAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativeArithmeticAffineSelfModule.toDistribMulAction

theorem invariant_coordinates_of_invariant (a : adjointSubalgebra) :
    invariantCoordinate (a : CoordinateRing) = a ∧ antiInvariantCoordinate (a : CoordinateRing) = 0 := by
  apply invariant_coordinates_unique
  simpa only [Subalgebra.coe_zero,zero_mul,add_zero] using! invariant_coordinates_reconstruct (a : CoordinateRing)

theorem invariant_coordinates_add (x y : CoordinateRing) :
    invariantCoordinate (x+y) = invariantCoordinate x + invariantCoordinate y ∧
    antiInvariantCoordinate (x+y) = antiInvariantCoordinate x + antiInvariantCoordinate y := by
  apply invariant_coordinates_unique
  rw [invariant_coordinates_reconstruct]
  change x+y = ((invariantCoordinate x : CoordinateRing)+(invariantCoordinate y : CoordinateRing)) +
    ((antiInvariantCoordinate x : CoordinateRing)+(antiInvariantCoordinate y : CoordinateRing))*c
  linear_combination -(invariant_coordinates_reconstruct x) -(invariant_coordinates_reconstruct y)

theorem invariant_coordinates_mul (x y : CoordinateRing) :
    invariantCoordinate (x*y) = invariantCoordinate x * invariantCoordinate y +
      invariantCSquare * antiInvariantCoordinate x * antiInvariantCoordinate y ∧
    antiInvariantCoordinate (x*y) = invariantCoordinate x * antiInvariantCoordinate y +
      antiInvariantCoordinate x * invariantCoordinate y := by
  apply invariant_coordinates_unique
  rw [invariant_coordinates_reconstruct]
  change x*y =
    (invariantCoordinate x : CoordinateRing)*(invariantCoordinate y : CoordinateRing) +
      c^2*(antiInvariantCoordinate x : CoordinateRing)*(antiInvariantCoordinate y : CoordinateRing) +
    ((invariantCoordinate x : CoordinateRing)*(antiInvariantCoordinate y : CoordinateRing) +
      (antiInvariantCoordinate x : CoordinateRing)*(invariantCoordinate y : CoordinateRing))*c
  calc
    x*y = ((invariantCoordinate x : CoordinateRing)+(antiInvariantCoordinate x : CoordinateRing)*c) *
        ((invariantCoordinate y : CoordinateRing)+(antiInvariantCoordinate y : CoordinateRing)*c) := by
      rw [invariant_coordinates_reconstruct,invariant_coordinates_reconstruct]
    _ = _ := by ring

end VasiuICM.StandardModularAdjointGenericObject
#print axioms VasiuICM.StandardModularAdjointGenericObject.invariant_coordinates_of_invariant
#print axioms VasiuICM.StandardModularAdjointGenericObject.invariant_coordinates_add
#print axioms VasiuICM.StandardModularAdjointGenericObject.invariant_coordinates_mul
