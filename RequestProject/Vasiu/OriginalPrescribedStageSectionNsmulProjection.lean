import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily
import RequestProject.Vasiu.NativeBaseChangeSectionNsmulProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Arbitrary original stage-family sections commute with scalar
multiplication under the ACTUAL universal Cartesian projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] {j : UnitDrinfeldLevel R}
  (E : OriginalPrescribedDrinfeldAlgebra R j)

theorem originalStageSection_nsmul_projection
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of E.carrier))) (originalStageMarkedFamily R E).family.hom)
    (r : ℕ) :
    ((originalStageMarkedFamily R E).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) r P).val ≫ pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) =
    P.val ≫ pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) ≫
      (universalAbelianScheme R).toCommGroupSchemeOver.mulByN r :=
  (universalAbelianScheme R).toCommGroupSchemeOver.nativeBaseChangeSection_nsmul_projection
    (originalStageCoefficientMap R E) P r

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSection_nsmul_projection
