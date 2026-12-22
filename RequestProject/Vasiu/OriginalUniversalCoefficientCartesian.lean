import RequestProject.Vasiu.OriginalPrescribedCoefficientStageMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

theorem originalUniversalCoefficientMap_cartesian :
    IsPullback (originalUniversalCoefficientMap R S) (universalAbelianScheme S).hom
      (universalAbelianScheme R).hom (Spec.map (CommRingCat.ofHom (coordMap R S))) := by
  apply IsPullback.of_iso_pullback
    ⟨(universalMarkedPresentation R).coefficientCarrierMap_over (coordMap R S)
      (universalMarkedPresentation S) (universalMarkedPresentation_map R S)⟩
    (originalUniversalCoefficientFamilyIso R S)
  · rfl
  · exact originalUniversalCoefficientFamilyIso_over R S

@[reassoc] theorem originalUniversalCoefficientMap_origin :
    (universalAbelianScheme S).one ≫ originalUniversalCoefficientMap R S =
      Spec.map (CommRingCat.ofHom (coordMap R S)) ≫ (universalAbelianScheme R).one := by
  change (universalAbelianScheme S).one ≫
    ((originalUniversalCoefficientFamilyIso R S).hom ≫ pullback.fst _ _) = _
  rw [← Category.assoc,originalUniversalCoefficientFamilyIso_one,
    AbelianSchemeCore.baseChange_one_comp_fst]
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalUniversalCoefficientMap_cartesian
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalUniversalCoefficientMap_origin
