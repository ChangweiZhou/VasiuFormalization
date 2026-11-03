import RequestProject.Reuse.LocalizationAdditiveCoherence
example (A : Type*) [CommRing A] (S : Submonoid A) [OreLocalization.OreSet S] :
    OreLocalization.instAddCommGroup (R := A) (X := A) (S := S) =
      (OreLocalization.instRing (R := A) (S := S)).toAddCommGroup :=
  VasiuICM.localization_addCommGroup_coherence A S
#print axioms VasiuICM.localization_addCommGroup_coherence
