import RequestProject.Vasiu.OriginalPrescribedStageSwapAlgebra
import RequestProject.Vasiu.DirectIteratedCartesianSectionComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual classifier isomorphism for the exchanged family identifies
it with the pullback of the unchanged stage along the produced swap map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance originalPrescribedStageSwapPullbackIsoGroundD : Algebra R D.carrier := outgoingSourceGroundAlgebra R D

 theorem originalStageSwap_classifier_square :
    Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
      (originalStageMarkedFamily R D).swap).toRingHom) =
    Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom) ≫
      originalStageCoefficientMap R D := by
  rw [originalStageSwapAlgebra_spec]
  exact (originalStageSwapMap_spec R D).1.symm.trans
    (congrArg (fun a => originalStageSwapMap R D ≫ a) D.baseMap_eq_spec)

def originalStageSwapPullbackIso :
    (originalStageMarkedFamily R D).family.carrier ≅
      ((originalStageMarkedFamily R D).baseChange (originalStageSwapAlgebra R D).toRingHom).family.carrier :=
  OriginalMarkedFamily.classifierPullbackIso R (originalStageMarkedFamily R D).swap ≪≫
    directIteratedCartesianIso (universalAbelianScheme R).hom (originalStageCoefficientMap R D)
      (Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom))
      (Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
        (originalStageMarkedFamily R D).swap).toRingHom)) (originalStageSwap_classifier_square R D)

theorem originalStageSwapPullbackIso_over :
    (originalStageSwapPullbackIso R D).hom ≫
      ((originalStageMarkedFamily R D).baseChange (originalStageSwapAlgebra R D).toRingHom).family.hom =
      (originalStageMarkedFamily R D).family.hom := by
  rw [originalStageSwapPullbackIso,Iso.trans_hom,Category.assoc]
  change (OriginalMarkedFamily.classifierPullbackIso R (originalStageMarkedFamily R D).swap).hom ≫
    (directIteratedCartesianIso _ _ _ _ _).hom ≫ pullback.snd _ _ = _
  rw [directIteratedCartesianIso_snd]
  exact (OriginalMarkedFamily.classifierPullbackIso_spec R (originalStageMarkedFamily R D).swap).1

theorem originalStageSwapPullbackIso_section
    (s t : SchemeHomOver (𝟙 (Spec (.of D.carrier))) (originalStageMarkedFamily R D).family.hom)
    (h : s.val ≫ OriginalMarkedFamily.classifierProjection R (originalStageMarkedFamily R D).swap =
      Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom) ≫ t.val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D)) :
    s.val ≫ (originalStageSwapPullbackIso R D).hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom)) t).val := by
  rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift]
  rw [originalStageSwapPullbackIso,Iso.trans_hom,← Category.assoc]
  change (s.val ≫ (OriginalMarkedFamily.classifierPullbackIso R
    (originalStageMarkedFamily R D).swap).hom) ≫ (directIteratedCartesianIso _ _ _ _ _).hom = _
  have hs : (s.val ≫ (OriginalMarkedFamily.classifierPullbackIso R
      (originalStageMarkedFamily R D).swap).hom) ≫
      pullback.snd (universalAbelianScheme R).hom
        (Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
          (originalStageMarkedFamily R D).swap).toRingHom)) = 𝟙 _ := by
    change (s.val ≫ (OriginalMarkedFamily.classifierPullbackIso R
      (originalStageMarkedFamily R D).swap).hom) ≫
      (universalMarkedPullbackObject R (OriginalMarkedFamily.classifierAlgHom R
        (originalStageMarkedFamily R D).swap)).hom = _
    rw [Category.assoc,(OriginalMarkedFamily.classifierPullbackIso_spec R
      (originalStageMarkedFamily R D).swap).1]
    change s.val ≫ (originalStageMarkedFamily R D).family.hom = 𝟙 _
    exact s.property
  exact directIteratedCartesianIso_section (universalAbelianScheme R).hom
    (originalStageCoefficientMap R D)
    (Spec.map (CommRingCat.ofHom (originalStageSwapAlgebra R D).toRingHom))
    (Spec.map (CommRingCat.ofHom (OriginalMarkedFamily.classifierAlgHom R
      (originalStageMarkedFamily R D).swap).toRingHom))
    (originalStageSwap_classifier_square R D)
    (s.val ≫ (OriginalMarkedFamily.classifierPullbackIso R
      (originalStageMarkedFamily R D).swap).hom) hs t.val t.property
    (by simpa only [OriginalMarkedFamily.classifierProjection,Category.assoc] using! h)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwap_classifier_square
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapPullbackIso_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageSwapPullbackIso_section
