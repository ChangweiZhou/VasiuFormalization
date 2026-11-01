import RequestProject.Reuse.LiteralSchemeTargetLift
import RequestProject.Reuse.GroupReadbackTargetLift

/-! Group-operation readback for the existing literal double target lift.
The abstract proof identifies maps by their projections, without expanding any
concrete arithmetic model. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback
variable {S T U V : Scheme} (A : CommGroupSchemeOver S) (G : CommGroupSchemeOver T)
    (b : S ⟶ V) (c₂ : V ⟶ U) (c₁ : U ⟶ T)
    (q : A.carrier ⟶ G.carrier)
    (r : Readback A G ((b ≫ c₂) ≫ c₁) q)
    (h : q ≫ G.hom = A.hom ≫ ((b ≫ c₂) ≫ c₁))

/-- The group-derived twice lifted map is exactly the literal scheme map. -/
theorem literalDoubleLiftMap_eq :
    targetLiftMap b c₂ (targetLift (b ≫ c₂) c₁ r) =
      LiteralSchemeLift.doubleLift q A.hom G.hom b c₂ c₁ h := by
  rfl

/-- All operations commute with the EXACT previously defined scheme lift. -/
def literalDoubleLiftReadback :
    Readback A ((G.baseChange c₁).baseChange c₂) b
      (LiteralSchemeLift.doubleLift q A.hom G.hom b c₂ c₁ h) := by
  rw [← literalDoubleLiftMap_eq A G b c₂ c₁ q r h]
  exact targetLift b c₂ (targetLift (b ≫ c₂) c₁ r)

end VasiuICM.TwoPatchGroupReflection.Readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.literalDoubleLiftMap_eq
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.literalDoubleLiftReadback
