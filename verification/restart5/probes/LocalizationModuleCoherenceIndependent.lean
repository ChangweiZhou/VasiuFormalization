import RequestProject.Reuse.LocalizationModuleCoherence
example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    OreLocalization.instModule (R := A) (X := A) (S := S) =
      @Semiring.toModule (OreLocalization S A)
        (OreLocalization.instSemiring (R := A) (S := S)) :=
  VasiuICM.localization_module_coherence A S
#print axioms VasiuICM.localization_module_coherence
