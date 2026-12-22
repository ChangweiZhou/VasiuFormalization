import RequestProject.Vasiu.OriginalMarkedClassifierNativeCoefficientMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeProjection
import RequestProject.Vasiu.WeierstrassCubicCoefficientCommutativeTriangle

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A literal classifier point determines the native coefficient-changed curve,
without claiming that its scalar map preserves the old coefficient algebra. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (f : D.carrier →+* T)
variable (hc : Spec.map (CommRingCat.ofHom f) ≫ D.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))
include hc

theorem classifierPoint_nativeCoefficient_comp :
    f.comp (algebraMap (CoordinateRing R) D.carrier) = (classifierAlgHom R M).toRingHom := by
  have hs : Spec.map (CommRingCat.ofHom (f.comp (algebraMap (CoordinateRing R) D.carrier))) =
      Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier) ≫
      CommRingCat.ofHom f) = _
    rw [Spec.map_comp]
    exact (congrArg (fun a => Spec.map (CommRingCat.ofHom f) ≫ a) D.baseMap_eq_spec).symm.trans hc
  exact congrArg (fun a => a.hom) (Spec.map_injective hs)

theorem classifierPoint_nativeCurve :
    (originalStageNativeCurve R D).map f = classifierNativeCurve R M := by
  change ((universalCurve R).map (algebraMap (CoordinateRing R) D.carrier)).map f =
    (universalCurve R).map (classifierAlgHom R M).toRingHom
  rw [WeierstrassCurve.map_map,classifierPoint_nativeCoefficient_comp R D M f hc]

@[reassoc] theorem classifierPoint_nativeCoefficient_triangle :
    projectiveCoefficientMap (originalStageNativeCurve R D) f ≫ originalStageNativeProjection R D =
      eqToHom (congrArg projectiveScheme (classifierPoint_nativeCurve R D M f hc)) ≫
        classifierNativeCoefficientMap R M :=
  projectiveCoefficientMap_comp_of_comp_eq (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier) f (classifierAlgHom R M).toRingHom
    (classifierPoint_nativeCoefficient_comp R D M f hc) (classifierPoint_nativeCurve R D M f hc)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_nativeCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_nativeCoefficient_triangle
