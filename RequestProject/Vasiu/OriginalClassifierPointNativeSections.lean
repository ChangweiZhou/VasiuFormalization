import RequestProject.Vasiu.OriginalClassifierPointNativeCurve
import RequestProject.Vasiu.OriginalMarkedClassifierNativeProjection
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionProjection
import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The arbitrary old-stage section transported along a classifier point is
exactly the normalized actual marking, by the two Cartesian projections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (f : D.carrier →+* T)
variable (hc : Spec.map (CommRingCat.ofHom f) ≫ D.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))

def classifierPointNativeCoefficientSection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (.of T))) (projectiveCommGroupScheme (classifierNativeCurve R M)).hom :=
  nativeCurveIdentitySectionEquiv ((originalStageNativeCurve R D).map f)
    (classifierNativeCurve R M) (classifierPoint_nativeCurve R D M f hc)
    (cyclicCoefficientSection (originalStageNativeCurve R D) f (originalStageNativeSection R D P))

theorem classifierPointNativeCoefficientSection_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (classifierPointNativeCoefficientSection R D M f hc P).val ≫
      classifierNativeCoefficientMap R M =
      Spec.map (CommRingCat.ofHom f) ≫ P.val := by
  change (nativeCurveIdentitySectionEquiv _ _ (classifierPoint_nativeCurve R D M f hc)
    (cyclicCoefficientSection _ f (originalStageNativeSection R D P))).val ≫ _ = _
  rw [nativeCurveIdentitySectionEquiv_val,Category.assoc,
    ← classifierPoint_nativeCoefficient_triangle R D M f hc,← Category.assoc,
    cyclicCoefficientSection_coefficientMap,Category.assoc,originalStageNativeSection_projection]

theorem classifierPointNativeCoefficientSection_eq
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hP : Spec.map (CommRingCat.ofHom f) ≫ P.val = (classifierProjectedSection R M U).val) :
    classifierPointNativeCoefficientSection R D M f hc P = classifierNativeSection R M U := by
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback (universalCurve R) (classifierAlgHom R M).toRingHom).hom_ext
  · rw [← classifierNativeCoefficientMap_eq]
    exact (classifierPointNativeCoefficientSection_projection R D M f hc P).trans
      (hP.trans (classifierNativeSection_coefficientMap R M U).symm)
  · exact (classifierPointNativeCoefficientSection R D M f hc P).property.trans
      (classifierNativeSection R M U).property.symm

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointNativeCoefficientSection_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointNativeCoefficientSection_eq
