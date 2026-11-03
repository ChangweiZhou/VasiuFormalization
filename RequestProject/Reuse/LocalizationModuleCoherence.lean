import RequestProject.Reuse.LocalizationAdditiveCoherence
noncomputable section
namespace VasiuICM

/-- The localized self-action is the existing multiplication self-action. -/
theorem localization_module_coherence (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    OreLocalization.instModule (R := A) (X := A) (S := S) =
      @Semiring.toModule (OreLocalization S A)
        (OreLocalization.instSemiring (R := A) (S := S)) := by
  apply Module.ext'
  intro r m
  rfl
end VasiuICM
#print axioms VasiuICM.localization_module_coherence
