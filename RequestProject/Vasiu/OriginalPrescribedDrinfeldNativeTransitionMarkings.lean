import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeStageReadbacks
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition
import RequestProject.Vasiu.CartesianPointedSectionProjectionExt

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual transition markings on the SAME Cartesian universal family.
The coefficient-restricted original section equals the literal multiple of
the upper native marking. No quotient comparison is assumed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalStageTransitionSection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of E.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).hom :=
  originalStageNativeSection R E (schemeHomOverComp
    (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
    (originalPrescribedDrinfeldTransitionMap_over R hij hthree D E) P)

theorem originalStageTransitionSection_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageTransitionSection R hij hthree D E P).val ≫
      originalStageNativeProjection R E =
      originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ P.val :=
  originalStageNativeSection_projection R E _

theorem originalStageNativeSection_ext
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of E.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).hom)
    (h : P.val ≫ originalStageNativeProjection R E =
      Q.val ≫ originalStageNativeProjection R E) : P = Q := by
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback (universalCurve R)
    (algebraMap (CoordinateRing R) E.carrier)).hom_ext
  · exact h
  · exact P.property.trans Q.property.symm

theorem originalStageTransition_first :
    originalStageTransitionSection R hij hthree D E D.first =
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (j.val/i.val) (originalStageNativeFirst R E) := by
  apply originalStageNativeSection_ext R E
  rw [originalStageTransitionSection_projection,originalStageNativeSection_nsmul_projection]
  exact originalPrescribedDrinfeldTransitionMap_first R hij hthree D E

theorem originalStageTransition_second :
    originalStageTransitionSection R hij hthree D E D.second =
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (j.val/i.val) (originalStageNativeSecond R E) := by
  apply originalStageNativeSection_ext R E
  rw [originalStageTransitionSection_projection,originalStageNativeSection_nsmul_projection]
  exact originalPrescribedDrinfeldTransitionMap_second R hij hthree D E

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeSection_ext
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageTransition_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageTransition_second
