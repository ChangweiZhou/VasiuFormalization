import RequestProject.Reuse.LocalizationRingSemiringCoherence
noncomputable section
namespace VasiuICM

theorem localization_addCommGroup_coherence (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    OreLocalization.instAddCommGroup (R := A) (X := A) (S := S) =
      (OreLocalization.instRing (R := A) (S := S)).toAddCommGroup := by
  rfl
end VasiuICM
#print axioms VasiuICM.localization_addCommGroup_coherence
