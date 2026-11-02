import RequestProject.Reuse.SameOriginalGroupPatchReadback
import RequestProject.Reuse.LiteralSchemeTargetLift

/-! Equality of the existing original-group restriction with the literal
scheme lift. Both maps and their source/target pullbacks remain unchanged. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open TwoPatchGroupReflection

theorem originalRestriction_eq_literal {U S S₀ : Scheme}
    (A : CommGroupSchemeOver U) (u : S ⟶ U) (u₀ : S₀ ⟶ U)
    (a : S ⟶ S₀) (ha : a ≫ u₀ = u) :
    SameOriginalPatch.restrictionMap A u u₀ a ha =
      LiteralSchemeLift.restriction A.hom u u₀ a ha := by
  apply pullback.hom_ext
  · exact (Readback.targetLiftOfEqMap_fst (Readback.projection A u) a u₀ ha.symm).trans
      (LiteralSchemeLift.restriction_fst A.hom u u₀ a ha).symm
  · exact (Readback.targetLiftOfEqMap_snd (Readback.projection A u) a u₀ ha.symm).trans
      (LiteralSchemeLift.restriction_snd A.hom u u₀ a ha).symm

end VasiuICM
#print axioms VasiuICM.originalRestriction_eq_literal
