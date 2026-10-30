import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData
import RequestProject.Vasiu.OriginalMarkedClassifierDegreeImageOverHom

/-! Literal Over-hom readbacks of BOTH actual complementary input sections. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryNativeFirst_overHom :
    schemeHomOverToOverHom (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb) =
      (((schemeHomOverToOverHom B)^d) ≫ nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb) ≫
      (classifierNativeGroupIso R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)).hom.hom.hom :=
  classifierNativeDegreeImage_overHom R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)
    (projectiveCommGroupScheme W) (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb) d B

theorem cyclicComplementaryNativeSecond_overHom :
    schemeHomOverToOverHom (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb) =
      (schemeHomOverToOverHom A ≫ nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb) ≫
      (classifierNativeGroupIso R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)).hom.hom.hom :=
  classifierNativeSection_image_eq_overHom R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)
    (projectiveCommGroupScheme W) (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb) A
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb) rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNativeFirst_overHom
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNativeSecond_overHom
