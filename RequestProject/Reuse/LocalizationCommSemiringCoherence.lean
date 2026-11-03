import RequestProject.Reuse.LocalizationRingSemiringCoherence

noncomputable section
namespace VasiuICM

/-- The same canonical localization OreSet and operations, with full semiring data. -/
theorem localization_commRing_toCommSemiring (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring =
      OreLocalization.instCommSemiring (R := A) (S := S) := by
  rfl

/-- Exact raw multiplicative path, not a new monoid structure. -/
theorem localization_commRing_toCommMonoid (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommRing (R := A) (S := S)).toCommMonoid =
      OreLocalization.instCommMonoid (R := A) (S := S) := by
  rfl

end VasiuICM
#print axioms VasiuICM.localization_commRing_toCommSemiring
#print axioms VasiuICM.localization_commRing_toCommMonoid
