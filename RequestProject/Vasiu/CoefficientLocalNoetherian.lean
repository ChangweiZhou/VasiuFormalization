import RequestProject.Vasiu.OriginalCoefficientPolynomialLocalTowers

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem coefficientLocal_noetherian_of_base [IsNoetherianRing R]
    (q : Ideal (CoordinateRing R)) [q.IsPrime] (h3 : IsUnit (3 : R)) :
    IsNoetherianRing (Localization.AtPrime q) := by
  letI : Module (CoordinateRing R) (CoordinateRing R) := Semiring.toModule
  letI : Algebra.Etale (Polynomial R) (CoordinateRing R) :=
    originalCoordinateRing_polynomialEtale R h3
  letI : IsNoetherianRing (CoordinateRing R) :=
    Algebra.FiniteType.isNoetherianRing (Polynomial R) (CoordinateRing R)
  infer_instance
end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientLocal_noetherian_of_base
