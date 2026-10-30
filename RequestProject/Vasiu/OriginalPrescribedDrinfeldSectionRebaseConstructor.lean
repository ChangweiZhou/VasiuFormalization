import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStage

/-! Exact whole-subtype constructor equation; downstream projection uses
congruence rather than reducing the dependent subtype projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageSectionRebase_constructor
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    originalStageSectionRebase R D P =
      (⟨P.val,P.property.trans D.baseMap_eq_spec⟩ :
        SchemeHomOver (originalStageCoefficientMap R D) (universalAbelianScheme R).hom) :=
  Eq.refl (⟨P.val,P.property.trans D.baseMap_eq_spec⟩ :
    SchemeHomOver (originalStageCoefficientMap R D) (universalAbelianScheme R).hom)

theorem originalStageSectionRebase_val
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageSectionRebase R D P).val = P.val :=
  congrArg Subtype.val (originalStageSectionRebase_constructor R D P)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSectionRebase_constructor
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSectionRebase_val
