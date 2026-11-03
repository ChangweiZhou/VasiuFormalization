import RequestProject.Reuse.LocalizationSemiringCoherence
noncomputable section
namespace VasiuICM
/-- The full existing ring projection has the same canonical semiring dictionary. -/
theorem localization_commRing_toSemiring (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring.toSemiring =
      OreLocalization.instSemiring (R := A) (S := S) := by
  rfl
end VasiuICM
#print axioms VasiuICM.localization_commRing_toSemiring
