import RequestProject.Vasiu.NativeCyclicNestedDegreeKernelScalar
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.OriginalMarkedClassifierImageOverHom

/-! The actual complementary kernel scalar identity as an Over morphism.
All concrete normalization is confined to the already proved scalar token. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

theorem cyclicNestedDegreeNativeFirst_kernel_overHom :
    schemeHomOverToOverHom
      (nativeCyclicHigherKernelFirst
        (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) N
        (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)) =
    (schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) ≫
      nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) ≫
      (classifierNativeGroupIso R0
        (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)).hom.hom.hom := by
  exact classifierNativeSection_image_eq_overHom R0
    (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
    (projectiveCommGroupScheme W)
    (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
    (nativeCyclicHigherKernelFirst W N A)
    (nativeCyclicHigherKernelFirst
      (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb) N
      (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb))
    (cyclicNestedDegreeNativeFirst_kernel R0 W e d N he hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeNativeFirst_kernel_overHom
