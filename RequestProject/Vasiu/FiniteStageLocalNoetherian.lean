import RequestProject.Vasiu.CoefficientLocalNoetherian
import RequestProject.Vasiu.FiniteStagePrimeLocalProperties

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsNoetherianRing R]

theorem finiteStageLocal_noetherian_of_base
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
    [Q.IsPrime] (h3 : IsUnit (3 : R)) : IsNoetherianRing (Localization.AtPrime Q) := by
  letI : Module (CoordinateRing R) (CoordinateRing R) := Semiring.toModule
  letI : Algebra.Etale (Polynomial R) (CoordinateRing R) := originalCoordinateRing_polynomialEtale R h3
  letI : IsNoetherianRing (CoordinateRing R) :=
    Algebra.FiniteType.isNoetherianRing (Polynomial R) (CoordinateRing R)
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI : Module D.carrier D.carrier := Semiring.toModule
  letI : Algebra.Etale (CoordinateRing R) D.carrier := finiteStage_coefficientEtale R i
  letI : IsNoetherianRing D.carrier :=
    Algebra.FiniteType.isNoetherianRing (CoordinateRing R) D.carrier
  infer_instance
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageLocal_noetherian_of_base
