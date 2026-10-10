import RequestProject.Vasiu.StandardModularDistinguishedCompatibleShearTower
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLimit

/-! # The coefficient-three automorphism of the original actual inverse limit

Apply limit functoriality to the proved natural automorphism of the existing
distinguished-fibre diagram. The original inverse limit, projections and
arithmetic structure map are retained, with no new geometric assumptions.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite

namespace VasiuICM.StandardModularDistinguishedCompatible

variable (R : Type) [CommRing R]

/-- The actual inverse limit inherits the coefficient-three tower automorphism. -/
def shearThreeLimitIso : inverseLimit R ≅ inverseLimit R :=
  HasLimit.isoOfNatIso (shearThreeDiagramIso R)

/-- Every original finite-level projection identifies the limit action with its literal shear. -/
@[reassoc] theorem shearThreeLimitIso_proj (i : Level R) :
    (shearThreeLimitIso R).hom ≫ proj R i =
      proj R i ≫ (shearThreeIso R i).hom :=
  HasLimit.isoOfNatIso_hom_π (shearThreeDiagramIso R) (op i)

/-- The inverse limit action projects to the already proved inverse at every original level. -/
@[reassoc] theorem shearThreeLimitIso_inv_proj (i : Level R) :
    (shearThreeLimitIso R).inv ≫ proj R i =
      proj R i ≫ (shearThreeIso R i).inv :=
  HasLimit.isoOfNatIso_inv_π (shearThreeDiagramIso R) (op i)

/-- The automorphism preserves the original arithmetic structure map. -/
@[reassoc] theorem shearThreeLimitIso_over :
    (shearThreeLimitIso R).hom ≫ limitStruct R = limitStruct R := by
  unfold limitStruct
  rw [← Category.assoc, shearThreeLimitIso_proj, Category.assoc, shearThreeIso_over]

/-- Its inverse preserves that same arithmetic structure map. -/
@[reassoc] theorem shearThreeLimitIso_inv_over :
    (shearThreeLimitIso R).inv ≫ limitStruct R = limitStruct R := by
  calc
    (shearThreeLimitIso R).inv ≫ limitStruct R =
        (shearThreeLimitIso R).inv ≫ ((shearThreeLimitIso R).hom ≫ limitStruct R) := by
      rw [shearThreeLimitIso_over]
    _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end VasiuICM.StandardModularDistinguishedCompatible
