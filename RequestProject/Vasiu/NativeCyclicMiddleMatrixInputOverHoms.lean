import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceSecondLift
import RequestProject.Vasiu.OriginalMarkedClassifierImageOverHom

/-! Both normalized input columns are actual images of their explicit
original source lifts. The new classifier is retained literally. -/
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

theorem cyclicMiddleMatrixNativeFirst_overHom :
    schemeHomOverToOverHom (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C) =
      (schemeHomOverToOverHom (cyclicMiddleMatrixSourceLift W e d N A B C) ≫
        nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) ≫
      (classifierNativeGroupIso R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)).hom.hom.hom := by
  apply classifierNativeSection_image_eq_overHom R0
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)
    (projectiveCommGroupScheme W) (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
    (cyclicMiddleMatrixSourceLift W e d N A B C)
  exact congrArg (classifierNativeSection R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C))
    (cyclicMiddleMatrixSourceLift_image W e d N he hu A B hb C).symm

theorem cyclicMiddleMatrixNativeSecond_overHom :
    schemeHomOverToOverHom (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C) =
      (schemeHomOverToOverHom (cyclicMiddleMatrixSourceSecondLift W e d N A B C) ≫
        nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) ≫
      (classifierNativeGroupIso R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)).hom.hom.hom := by
  apply classifierNativeSection_image_eq_overHom R0
    (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)
    (projectiveCommGroupScheme W) (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
    (cyclicMiddleMatrixSourceSecondLift W e d N A B C)
  exact congrArg (classifierNativeSection R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C))
    (cyclicMiddleMatrixSourceSecondLift_image W e d N he hu A B hb C).symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixNativeFirst_overHom
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixNativeSecond_overHom
