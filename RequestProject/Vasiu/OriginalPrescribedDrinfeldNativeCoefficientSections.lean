import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeCoefficientTriangle
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionProjection
import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal coefficient transport of an ARBITRARY marked section over the
original lower finite stage. The section need not descend to the universal
base. Its two cartesian projection equations produce the comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R]
  {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

local notation "τ" => AlgHom.toRingHom (originalPrescribedDrinfeldTransition R hij hthree D E)
local notation "hcurve" => originalStageNativeCurve_transition R hij hthree D E

def originalStageNativeCoefficientSection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of E.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve R E)).hom :=
  nativeCurveIdentitySectionEquiv ((originalStageNativeCurve R D).map τ)
    (originalStageNativeCurve R E) hcurve
    (cyclicCoefficientSection (originalStageNativeCurve R D) τ
      (originalStageNativeSection R D P))

theorem originalStageNativeCoefficientSection_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageNativeCoefficientSection R hij hthree D E P).val ≫
      originalStageNativeProjection R E =
    originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ P.val := by
  change (nativeCurveIdentitySectionEquiv _ _ hcurve
    (cyclicCoefficientSection (originalStageNativeCurve R D) τ
      (originalStageNativeSection R D P))).val ≫ _ = _
  rw [nativeCurveIdentitySectionEquiv_val, Category.assoc,
    ← originalStageNativeCoefficient_triangle, ← Category.assoc,
    cyclicCoefficientSection_coefficientMap, Category.assoc,
    originalStageNativeSection_projection, originalPrescribedDrinfeldTransition_spec]

theorem originalStageNativeCoefficientSection_eq
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    originalStageNativeCoefficientSection R hij hthree D E P =
      originalStageNativeSection R E (schemeHomOverComp
        (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
        (originalPrescribedDrinfeldTransitionMap_over R hij hthree D E) P) := by
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback (universalCurve R)
    (algebraMap (CoordinateRing R) E.carrier)).hom_ext
  · exact (originalStageNativeCoefficientSection_projection R hij hthree D E P).trans
      ((schemeHomOverComp_coe
        (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
        (originalPrescribedDrinfeldTransitionMap_over R hij hthree D E) P).symm.trans
        (originalStageNativeSection_projection R E _).symm)
  · exact (originalStageNativeCoefficientSection R hij hthree D E P).property.trans
      (originalStageNativeSection R E (schemeHomOverComp
        (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
        (originalPrescribedDrinfeldTransitionMap_over R hij hthree D E) P)).property.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCoefficientSection_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCoefficientSection_eq
