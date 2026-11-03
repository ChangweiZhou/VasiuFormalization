import RequestProject.Reuse.LocalizationRingSemiringCoherence
import Mathlib.Algebra.Polynomial.Basic
noncomputable section
namespace VasiuICM

theorem localization_polynomial_commSemiring_carrier (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    @Polynomial (Localization S)
      (OreLocalization.instCommSemiring (R := A) (S := S)).toSemiring =
    @Polynomial (Localization S)
      (OreLocalization.instSemiring (R := A) (S := S)) :=
  congrArg (fun s : Semiring (Localization S) => @Polynomial (Localization S) s)
    (localization_commSemiring_toSemiring A S)

theorem localization_polynomial_commRing_carrier (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    @Polynomial (Localization S)
      (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring.toSemiring =
    @Polynomial (Localization S)
      (OreLocalization.instSemiring (R := A) (S := S)) :=
  congrArg (fun s : Semiring (Localization S) => @Polynomial (Localization S) s)
    (localization_commRing_toSemiring A S)
end VasiuICM
#print axioms VasiuICM.localization_polynomial_commSemiring_carrier
#print axioms VasiuICM.localization_polynomial_commRing_carrier
