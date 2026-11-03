import Mathlib.RingTheory.Localization.AtPrime.Basic
noncomputable section
namespace VasiuICM

/-- Equality of the existing canonical dictionaries, with the same OreSet throughout. -/
theorem localization_commSemiring_toSemiring (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] :
    (OreLocalization.instCommSemiring (R := A) (S := S)).toSemiring =
      OreLocalization.instSemiring (R := A) (S := S) := by
  rfl

end VasiuICM
#print axioms VasiuICM.localization_commSemiring_toSemiring
