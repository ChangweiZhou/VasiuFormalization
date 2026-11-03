import RequestProject.Reuse.PrincipalIdealDivision

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsDomain A] (E : A) (hE : E ≠ 0) (σ : A →+* A)

def principalDividedFrobenius : (Ideal.span {E}) →ₛₗ[σ] A where
  toFun z := σ ((principalIdealCoordinateEquiv A E hE).symm z)
  map_add' z w := by rw [map_add, map_add]
  map_smul' a z := by
    change σ ((principalIdealCoordinateEquiv A E hE).symm (a • z)) =
      σ a * σ ((principalIdealCoordinateEquiv A E hE).symm z)
    rw [map_smul]
    exact map_mul σ a _

theorem principalDividedFrobenius_coordinate (a : A) :
    principalDividedFrobenius A E hE σ (principalIdealCoordinateEquiv A E hE a) = σ a := by
  change σ ((principalIdealCoordinateEquiv A E hE).symm
    (principalIdealCoordinateEquiv A E hE a)) = σ a
  rw [LinearEquiv.symm_apply_apply]

theorem principalDividedFrobenius_generator :
    principalDividedFrobenius A E hE σ (principalIdealGenerator A E) = 1 := by
  rw [← principalIdealCoordinateEquiv_one A E hE, principalDividedFrobenius_coordinate, map_one]

theorem principalDividedFrobenius_relation (z : Ideal.span {E}) :
    σ (z : A) = σ E * principalDividedFrobenius A E hE σ z := by
  change σ (z : A) = σ E * σ ((principalIdealCoordinateEquiv A E hE).symm z)
  rw [← principalIdealCoordinateEquiv_symm_mul A E hE z, map_mul, mul_comm]

end VasiuICM
