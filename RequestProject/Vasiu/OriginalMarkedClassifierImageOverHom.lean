import RequestProject.Vasiu.OriginalMarkedClassifierNativeSectionHom
import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An opaque represented-section receiver for a normalized image equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierNativeSection_image_eq_overHom
    (G : CommGroupSchemeOver (Spec (CommRingCat.of T)))
    (φ : G.overObj ⟶ M.family.toCommGroupSchemeOver.overObj)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) G.hom)
    (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of T)))
      (projectiveCommGroupScheme (classifierNativeCurve R0 M)).hom)
    (hQ : Q = classifierNativeSection R0 M
      (G.cyclicImageFirst M.family.toCommGroupSchemeOver φ P)) :
    schemeHomOverToOverHom Q =
      (schemeHomOverToOverHom P ≫ φ) ≫
        (classifierNativeGroupIso R0 M).hom.hom.hom := by
  rw [hQ, classifierNativeSection_overHom]
  simp only [CommGroupSchemeOver.cyclicImageFirst,
    schemeHomOverToOverHom_overHomToSchemeHomOver]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_image_eq_overHom
