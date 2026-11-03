import RequestProject.Reuse.PrincipalIdealDivision
import Mathlib.Algebra.Regular.Basic

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (E : A) (hE : IsRegular E)

def regularPrincipalIdealCoordinateEquiv : A ≃ₗ[A] (Ideal.span {E}) :=
  (LinearEquiv.ofInjective (LinearMap.toSpanSingleton A A E) hE.right).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton E))

theorem regularPrincipalIdealCoordinateEquiv_apply (a : A) :
    (regularPrincipalIdealCoordinateEquiv A E hE a : A) = a*E := rfl

theorem regularPrincipalIdealCoordinateEquiv_symm_mul (z : Ideal.span {E}) :
    (regularPrincipalIdealCoordinateEquiv A E hE).symm z * E = (z : A) := by
  exact congrArg Subtype.val ((regularPrincipalIdealCoordinateEquiv A E hE).apply_symm_apply z)

theorem regularPrincipalIdealCoordinateEquiv_one :
    regularPrincipalIdealCoordinateEquiv A E hE 1 = principalIdealGenerator A E := by
  apply Subtype.ext
  exact one_mul E

end VasiuICM
