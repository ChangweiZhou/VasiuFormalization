import RequestProject.Vasiu.OriginalClassifierPointNativeSections

/-! Opaque whole-section readback for the actual classifier-point transport.
This prevents concrete stage applications from reducing the dependent
curve-equality transport through the full quotient construction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open WeierstrassCubic OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (f : D.carrier →+* T)
variable (hc : Spec.map (CommRingCat.ofHom f) ≫ D.baseMap =
  Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom))

theorem classifierPointNativeCoefficientSection_literal
    (h : (originalStageNativeCurve R D).map f = classifierNativeCurve R M)
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    nativeCurveIdentitySectionEquiv ((originalStageNativeCurve R D).map f)
      (classifierNativeCurve R M) h
      (cyclicCoefficientSection (originalStageNativeCurve R D) f (originalStageNativeSection R D P)) =
    classifierPointNativeCoefficientSection R D M f hc P := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPointNativeCoefficientSection_literal
