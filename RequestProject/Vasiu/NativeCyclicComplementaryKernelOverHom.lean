import RequestProject.Vasiu.NativeCyclicComplementaryKernelScalar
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
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryNativeFirst_kernel_overHom :
    schemeHomOverToOverHom
      (nativeCyclicHigherKernelFirst
        (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
        (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)) =
    (schemeHomOverToOverHom (nativeCyclicHigherKernelSecond W (d*N) B) ≫
      nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb) ≫
      (classifierNativeGroupIso R0
        (cyclicComplementaryMarkedSource W d N hd hu A B hb)).hom.hom.hom := by
  exact classifierNativeSection_image_eq_overHom R0
    (cyclicComplementaryMarkedSource W d N hd hu A B hb)
    (projectiveCommGroupScheme W)
    (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb)
    (nativeCyclicHigherKernelSecond W (d*N) B)
    (nativeCyclicHigherKernelFirst
      (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
      (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb))
    (cyclicComplementaryNativeFirst_kernel R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNativeFirst_kernel_overHom
