import RequestProject.Vasiu.MarkedPresentationCoefficientFamilyIso
import RequestProject.Vasiu.StandardModularUniversalAbelianScheme
import RequestProject.Vasiu.StandardModularLevelThreeNormalBaseChange
import RequestProject.Vasiu.IntegralUniversalIntrinsicDrinfeldBasis
import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Vasiu.SeparatedOfOverBaseCarrierIso
import RequestProject.Vasiu.StandardModularUniversalProjectiveRelativeDimension

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic StandardModularUniversalProjectiveCurve
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

 theorem universalMarkedPresentation_map :
    (universalMarkedPresentation R).map (coordMap R S) = universalMarkedPresentation S := by
  apply MarkedPresentation.ext
  · exact map_universalCurve R S
  · ext <;> simp [MarkedPresentation.map, universalMarkedPresentation,
      universalCoordinateMarking, VasiuFLT.ModularCurve.LevelPData.map,
      coordMap_bCoord, coordMap_cCoord]

/-- The actual original native family over S, not a newly chosen model. -/
def originalUniversalCoefficientFamilyIso :
    (universalAbelianScheme S).carrier ≅
      ((universalAbelianScheme R).baseChange
        (Spec.map (CommRingCat.ofHom (coordMap R S)))).carrier :=
  (universalMarkedPresentation R).coefficientFamilyIsoOfEq (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

 theorem originalUniversalCoefficientFamilyIso_over :
    (originalUniversalCoefficientFamilyIso R S).hom ≫
      ((universalAbelianScheme R).baseChange
        (Spec.map (CommRingCat.ofHom (coordMap R S)))).hom =
      (universalAbelianScheme S).hom :=
  (universalMarkedPresentation R).coefficientFamilyIsoOfEq_over (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

 theorem originalUniversalCoefficientFamilyIso_first :
    (universalIntrinsicFirst S).val ≫ (originalUniversalCoefficientFamilyIso R S).hom =
      sectionBaseChangeLift (universalAbelianScheme R).hom
        (universalIntrinsicFirst R).val (universalIntrinsicFirst R).property
        (Spec.map (CommRingCat.ofHom (coordMap R S))) := by
  simpa only [universalIntrinsicFirst_val] using!
    (universalMarkedPresentation R).coefficientFamilyIsoOfEq_first (coordMap R S)
      (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

 theorem originalUniversalCoefficientFamilyIso_second :
    (universalIntrinsicSecond S).val ≫ (originalUniversalCoefficientFamilyIso R S).hom =
      sectionBaseChangeLift (universalAbelianScheme R).hom
        (universalIntrinsicSecond R).val (universalIntrinsicSecond R).property
        (Spec.map (CommRingCat.ofHom (coordMap R S))) := by
  simpa only [universalIntrinsicSecond_val] using!
    (universalMarkedPresentation R).coefficientFamilyIsoOfEq_second (coordMap R S)
      (universalMarkedPresentation S) (universalMarkedPresentation_map R S)

 theorem originalUniversalCoefficientFamilyIso_one :
    (universalAbelianScheme S).one ≫ (originalUniversalCoefficientFamilyIso R S).hom =
      ((universalAbelianScheme R).baseChange
        (Spec.map (CommRingCat.ofHom (coordMap R S)))).one := by
  have h := (universalMarkedPresentation R).coefficientFamilyIsoOfEq_origin (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S)
  refine h.trans ?_
  apply pullback.hom_ext
  · exact (sectionBaseChangeLift_fst _ _ _ _).trans
      ((universalAbelianScheme R).baseChange_one_comp_fst _).symm
  · exact (sectionBaseChangeLift_snd _ _ _ _).trans
      ((universalAbelianScheme R).baseChange _).one_hom.symm

local instance universalCoefficientRelativeDimension :
    SmoothOfRelativeDimension 1 (universalAbelianScheme S).hom :=
  projectiveCurveToBase_smoothOfRelativeDimension S

/-- The same iso respects the separately constructed native group structures. -/
def originalUniversalCoefficientGroupIso :
    Grp.mk (universalAbelianScheme S).toCommGroupSchemeOver.overObj ≅
      Grp.mk ((universalAbelianScheme R).baseChange
        (Spec.map (CommRingCat.ofHom (coordMap R S)))).toCommGroupSchemeOver.overObj := by
  let H := ((universalAbelianScheme R).baseChange
    (Spec.map (CommRingCat.ofHom (coordMap R S)))).toCommGroupSchemeOver
  letI : IsSeparated H.hom := isSeparated_of_overBase_carrierIso
    (universalAbelianScheme S).hom H.hom
    (originalUniversalCoefficientFamilyIso R S) (originalUniversalCoefficientFamilyIso_over R S)
  exact (universalAbelianScheme S).pointedGroupObjectIso H
    (originalUniversalCoefficientFamilyIso R S)
    (originalUniversalCoefficientFamilyIso_over R S)
    (originalUniversalCoefficientFamilyIso_one R S)

@[simp] theorem originalUniversalCoefficientGroupIso_hom_left :
    (originalUniversalCoefficientGroupIso R S).hom.hom.hom.left =
      (originalUniversalCoefficientFamilyIso R S).hom := by
  simp [originalUniversalCoefficientGroupIso]
end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalUniversalCoefficientFamilyIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalUniversalCoefficientFamilyIso_first
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalUniversalCoefficientFamilyIso_second
#print axioms VasiuICM.StandardModularIntegralLevelThree.originalUniversalCoefficientGroupIso
