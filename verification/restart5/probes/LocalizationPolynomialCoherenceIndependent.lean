import RequestProject.Reuse.LocalizationPolynomialCoherence
noncomputable section
namespace VasiuICM

example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    @Polynomial (Localization S)
      (OreLocalization.instCommSemiring (R := A) (S := S)).toSemiring =
    @Polynomial (Localization S)
      (OreLocalization.instSemiring (R := A) (S := S)) :=
  localization_polynomial_commSemiring_carrier A S

example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    @Polynomial (Localization S)
      (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring.toSemiring =
    @Polynomial (Localization S)
      (OreLocalization.instSemiring (R := A) (S := S)) :=
  localization_polynomial_commRing_carrier A S
end VasiuICM
#print axioms VasiuICM.localization_polynomial_commSemiring_carrier
#print axioms VasiuICM.localization_polynomial_commRing_carrier
