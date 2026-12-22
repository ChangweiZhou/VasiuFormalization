import RequestProject.Vasiu.OriginalPrescribedStageMarkedFamily
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition
import RequestProject.Vasiu.DirectIteratedCartesianSectionComparison
import RequestProject.Vasiu.OriginalLocalMarkedPresentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The UNCHANGED original universal stage family at E is the actual
coefficient pullback of the original stage family at D. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

abbrev originalStageFamilyTransitionBase :=
  Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom)

theorem originalStageFamilyTransition_coefficient :
    originalStageCoefficientMap R E =
      originalStageFamilyTransitionBase R hij hthree D E ≫ originalStageCoefficientMap R D := by
  symm
  change Spec.map (CommRingCat.ofHom
    (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom) ≫
      originalStageCoefficientMap R D = originalStageCoefficientMap R E
  rw [originalPrescribedDrinfeldTransition_spec]
  change originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫
    Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier)) =
    Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) E.carrier))
  rw [← D.baseMap_eq_spec,← E.baseMap_eq_spec]
  exact originalPrescribedDrinfeldTransitionMap_over R hij hthree D E

def originalStageFamilyBaseChangeIso :
    (originalStageMarkedFamily R E).family.carrier ≅
      ((originalStageMarkedFamily R D).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family.carrier :=
  directIteratedCartesianIso (universalAbelianScheme R).hom
    (originalStageCoefficientMap R D) (originalStageFamilyTransitionBase R hij hthree D E)
    (originalStageCoefficientMap R E) (originalStageFamilyTransition_coefficient R hij hthree D E)

theorem originalStageFamilyBaseChangeIso_over :
    (originalStageFamilyBaseChangeIso R hij hthree D E).hom ≫
      ((originalStageMarkedFamily R D).baseChange
        (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom).family.hom =
      (originalStageMarkedFamily R E).family.hom :=
  directIteratedCartesianIso_snd _ _ _ _ _

@[reassoc] theorem originalStageFamilyBaseChangeIso_projection :
    (originalStageFamilyBaseChangeIso R hij hthree D E).hom ≫
      pullback.fst (originalStageMarkedFamily R D).family.hom
        (originalStageFamilyTransitionBase R hij hthree D E) ≫
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D) =
      pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) :=
  directIteratedCartesianIso_fst_fst _ _ _ _ _

theorem originalStageFamilyBaseChangeIso_section
    (P : SchemeHomOver (𝟙 (Spec (.of D.carrier))) (originalStageMarkedFamily R D).family.hom)
    (Q : SchemeHomOver (𝟙 (Spec (.of E.carrier))) (originalStageMarkedFamily R E).family.hom)
    (hPQ : Q.val ≫ pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R E) =
      originalStageFamilyTransitionBase R hij hthree D E ≫ P.val ≫
        pullback.fst (universalAbelianScheme R).hom (originalStageCoefficientMap R D)) :
    Q.val ≫ (originalStageFamilyBaseChangeIso R hij hthree D E).hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (originalStageFamilyTransitionBase R hij hthree D E) P).val := by
  rw [AbelianSchemeCore.localMarkedLiftSection_eq_sectionBaseChangeLift]
  exact directIteratedCartesianIso_section (universalAbelianScheme R).hom
    (originalStageCoefficientMap R D) (originalStageFamilyTransitionBase R hij hthree D E)
    (originalStageCoefficientMap R E) (originalStageFamilyTransition_coefficient R hij hthree D E)
    Q.val Q.property P.val P.property hPQ

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyTransition_coefficient
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageFamilyBaseChangeIso_section
