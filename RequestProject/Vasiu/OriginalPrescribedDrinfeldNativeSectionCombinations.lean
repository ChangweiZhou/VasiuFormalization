import RequestProject.Vasiu.BaseChangeGroupIsoSectionCombinations
import RequestProject.Vasiu.SectionBaseEqualityCombinations
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeGroupProjection
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeTransitionMarkings
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSectionRebaseConstructor

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native stage transport respects literal linear combinations. All concrete
projection and subtype conversions use named equations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

private theorem nativeProject_originalSection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (universalAbelianScheme R).toCommGroupSchemeOver.groupIsoProjectSection
      (originalStageCoefficientMap R D)
      (projectiveCommGroupScheme (originalStageNativeCurve R D))
      (originalStageNativeGroupIso R D) (originalStageNativeSection R D P) =
      originalStageSectionRebase R D P := by
  apply Subtype.ext
  rw [CommGroupSchemeOver.groupIsoProjectSection_val, Category.assoc,
    originalStageNativeGroupIso_inv_projection, originalStageNativeSection_projection,
    originalStageSectionRebase_val]

theorem originalStageNativeSection_linComb_projection
    (P Q : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (a b : ℕ) :
    ((projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.linCombOver
      (𝟙 _) (originalStageNativeSection R D P) (originalStageNativeSection R D Q) a b).val ≫
        originalStageNativeProjection R D =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
        D.baseMap P Q a b).val := by
  have hh := congrArg Subtype.val
    ((universalAbelianScheme R).toCommGroupSchemeOver.groupIsoProjectSection_linComb
      (originalStageCoefficientMap R D)
      (projectiveCommGroupScheme (originalStageNativeCurve R D))
      (originalStageNativeGroupIso R D)
      (originalStageNativeSection R D P) (originalStageNativeSection R D Q) a b)
  rw [CommGroupSchemeOver.groupIsoProjectSection_val, Category.assoc,
    originalStageNativeGroupIso_inv_projection,
    nativeProject_originalSection, nativeProject_originalSection,
    originalStageSectionRebase_constructor, originalStageSectionRebase_constructor] at hh
  exact hh.trans ((universalAbelianScheme R).toCommGroupSchemeOver.linComb_baseEquality_val
    D.baseMap (originalStageCoefficientMap R D) D.baseMap_eq_spec P Q a b)

theorem originalStageNativeSection_linComb
    (P Q : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) (a b : ℕ) :
    originalStageNativeSection R D
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
        D.baseMap P Q a b) =
    (projectiveCommGroupScheme (originalStageNativeCurve R D)).toAnthropicRelativeGroupLaw.linCombOver
      (𝟙 _) (originalStageNativeSection R D P) (originalStageNativeSection R D Q) a b := by
  apply originalStageNativeSection_ext R D
  rw [originalStageNativeSection_projection, originalStageNativeSection_linComb_projection]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_linComb_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_linComb
