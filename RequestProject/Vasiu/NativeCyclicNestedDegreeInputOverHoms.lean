import RequestProject.Vasiu.NativeCyclicNestedDegreeNormalizedInput
import RequestProject.Vasiu.OriginalMarkedClassifierDegreeImageOverHom

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

theorem cyclicNestedDegreeNativeFirst_overHom :
    schemeHomOverToOverHom (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb) =
      (((schemeHomOverToOverHom A)) ≫ nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) ≫
      (classifierNativeGroupIso R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)).hom.hom.hom :=
  classifierNativeSection_image_eq_overHom R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (projectiveCommGroupScheme W) (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
    A (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb) rfl

theorem cyclicNestedDegreeNativeSecond_overHom :
    schemeHomOverToOverHom (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb) =
      (((schemeHomOverToOverHom B)^e) ≫ nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) ≫
      (classifierNativeGroupIso R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)).hom.hom.hom :=
  classifierNativeDegreeImage_overHom R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (projectiveCommGroupScheme W) (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) e B

end VasiuICM.WeierstrassCubic
