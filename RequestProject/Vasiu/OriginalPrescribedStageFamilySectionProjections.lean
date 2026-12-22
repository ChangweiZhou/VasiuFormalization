import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily
import RequestProject.Vasiu.OriginalLocalMarkedPresentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual unchanged-stage lifted-section projections, with explicit opaque
rebased value equations to avoid reduction of dependent proof fields. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

theorem originalStageIntrinsicSection_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageIntrinsicSection R D P).val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) = P.val :=
  (congrArg Subtype.val ((universalAbelianScheme R).toCommGroupSchemeOver.baseChangeProjectSection_lift
    (originalStageCoefficientMap R D) (originalStageSectionRebase R D P))).trans
      (originalStageSectionRebase_val R D P)

theorem originalStageIntrinsicSection_nsmul_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (k : ℕ) :
    ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) k (originalStageIntrinsicSection R D P)).val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
    ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul D.baseMap k P).val := by
  have hm : (originalStageMarkedFamily R D).family.toCommGroupSchemeOver.mulByN k ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) ≫
        (universalAbelianScheme R).toCommGroupSchemeOver.mulByN k :=
    (universalAbelianScheme R).toCommGroupSchemeOver.mulByN_baseChange
      (originalStageCoefficientMap R D) k
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val,
    Category.assoc,hm,← Category.assoc,originalStageIntrinsicSection_projection]

theorem originalStageMarkedFamily_first_projection :
    (originalStageMarkedFamily R D).first.val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
        originalStageCoefficientMap R D ≫ (universalIntrinsicFirst R).val := by
  change ((universalAbelianScheme R).localMarkedLiftSection (originalStageCoefficientMap R D)
    (universalIntrinsicFirst R)).val ≫ _ = _
  rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,sectionBaseChangeLift_fst]

theorem originalStageMarkedFamily_second_projection :
    (originalStageMarkedFamily R D).second.val ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
        originalStageCoefficientMap R D ≫ (universalIntrinsicSecond R).val := by
  change ((universalAbelianScheme R).localMarkedLiftSection (originalStageCoefficientMap R D)
    (universalIntrinsicSecond R)).val ≫ _ = _
  rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift,sectionBaseChangeLift_fst]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsicSection_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageIntrinsicSection_nsmul_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMarkedFamily_first_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageMarkedFamily_second_projection
