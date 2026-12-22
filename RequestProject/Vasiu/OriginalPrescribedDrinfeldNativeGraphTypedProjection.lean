import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStageMapEquations

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Diagnostic bounded graph projection with literal P.val and an explicit
fixed coefficient-map witness, not a subtype projection of the rebased pair. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageSection_coefficient_over
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    P.val ≫ (universalAbelianScheme R).hom = originalStageCoefficientMap R D :=
  P.property.trans D.baseMap_eq_spec

theorem originalStageTypedGraph_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (hP : P.val ≫ (universalAbelianScheme R).hom = originalStageCoefficientMap R D) :
    graphOver (g := originalStageCoefficientMap R D) (universalAbelianScheme R).hom P.val hP ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) = P.val :=
  graphOver_fst (g := originalStageCoefficientMap R D) (universalAbelianScheme R).hom P.val hP

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSection_coefficient_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageTypedGraph_projection
