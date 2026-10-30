import RequestProject.Vasiu.OriginalMarkedClassifierNativeSections

/-! Exact represented-section readback for the constructed native group iso. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open WeierstrassCubic
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem classifierNativeSection_overHom
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) :
    schemeHomOverToOverHom (classifierNativeSection R0 M P) =
      schemeHomOverToOverHom P ≫ (classifierNativeGroupIso R0 M).hom.hom.hom := by
  apply Over.OverMorphism.ext
  change P.val ≫ (classifierNativeIso R0 M).hom =
    P.val ≫ (classifierNativeGroupIso R0 M).hom.hom.hom.left
  rw [classifierNativeGroupIso_hom_left]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_overHom
