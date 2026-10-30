import RequestProject.Vasiu.NativeCyclicMiddleMatrixKernelScalar
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.OriginalMarkedClassifierImageOverHom

/-! The actual arbitrary-middle-matrix kernel scalar identity as an Over morphism.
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
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

theorem cyclicMiddleMatrixNativeFirst_kernel_overHom :
    schemeHomOverToOverHom
      (nativeCyclicHigherKernelFirst
        (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) N
        (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)) =
    (schemeHomOverToOverHom (cyclicMiddleMatrixSourceKernel W e d N A B C) ≫
      nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) ≫
      (classifierNativeGroupIso R0
        (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)).hom.hom.hom := by
  exact classifierNativeSection_image_eq_overHom R0
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)
    (projectiveCommGroupScheme W)
    (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
    (cyclicMiddleMatrixSourceKernel W e d N A B C)
    (nativeCyclicHigherKernelFirst
      (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) N
      (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C))
    (cyclicMiddleMatrixNativeFirst_kernel R0 W e d N he hu A B hb C)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixNativeFirst_kernel_overHom
