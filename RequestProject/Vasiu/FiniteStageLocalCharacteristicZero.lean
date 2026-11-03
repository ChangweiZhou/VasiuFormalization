import RequestProject.Vasiu.FiniteStagePrimeLocalProperties
import RequestProject.Vasiu.OriginalCoefficientPolynomialLocalTowers
import Mathlib.Algebra.CharP.Algebra

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

/-- Characteristic zero follows through the actual two faithfully flat local maps. -/
theorem finiteStageLocal_charZero (h3 : IsUnit (3 : R)) :
    CharZero (Localization.AtPrime Q) := by
  let q := finiteStageCoefficientPrime R i Q
  let P := CoefficientParameterLocalRing R q
  let A := Localization.AtPrime q
  letI : CharZero P := charZero_of_injective_algebraMap
    (IsLocalization.injective P (coefficientParameterPrime R q).primeCompl_le_nonZeroDivisors)
  letI : Module.Flat P A := coefficientParameterLocal_flat R q h3
  letI : IsLocalHom (algebraMap P A) := coefficientParameterLocal_isLocalHom R q
  letI : Module.FaithfullyFlat P A := Module.FaithfullyFlat.of_flat_of_isLocalHom
  letI : CharZero A := Algebra.charZero_of_charZero P A
  letI : Module.FaithfullyFlat (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q) :=
    finiteStageCoefficientLocal_faithfullyFlat R i Q
  exact Algebra.charZero_of_charZero (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageLocal_charZero
