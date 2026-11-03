import RequestProject.Reuse.LocalizationCommSemiringCoherence

noncomputable section
namespace VasiuICM

/-- The same canonical localization OreSet and operations, with full semiring data. -/
example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommRing (R := A) (S := S)).toCommSemiring =
      OreLocalization.instCommSemiring (R := A) (S := S) := localization_commRing_toCommSemiring A S

/-- Exact raw multiplicative path, not a new monoid structure. -/
example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommRing (R := A) (S := S)).toCommMonoid =
      OreLocalization.instCommMonoid (R := A) (S := S) := localization_commRing_toCommMonoid A S

end VasiuICM
#print axioms VasiuICM.localization_commRing_toCommSemiring
#print axioms VasiuICM.localization_commRing_toCommMonoid
