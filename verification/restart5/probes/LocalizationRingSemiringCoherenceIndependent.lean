import RequestProject.Reuse.LocalizationRingSemiringCoherence
example (A : Type*) [CommRing A] (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring.toSemiring =
      OreLocalization.instSemiring (R := A) (S := S) :=
  VasiuICM.localization_commRing_toSemiring A S
#print axioms VasiuICM.localization_commRing_toSemiring
