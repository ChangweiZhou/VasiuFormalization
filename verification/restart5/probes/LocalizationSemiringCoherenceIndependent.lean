import RequestProject.Reuse.LocalizationSemiringCoherence
example (A : Type*) [CommRing A] (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommSemiring (R := A) (S := S)).toSemiring =
      OreLocalization.instSemiring (R := A) (S := S) :=
  VasiuICM.localization_commSemiring_toSemiring A S
#print axioms VasiuICM.localization_commSemiring_toSemiring
