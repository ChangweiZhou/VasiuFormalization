import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections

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
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

theorem cyclicMiddleMatrixHigherFirst_as_second_image :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C).val =
      ((projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).cyclicImageFirst
        (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver
        (cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C) (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)).val := rfl

theorem cyclicMiddleMatrixHigherSecond_as_second_image :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C).val =
      ((projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).cyclicDegreeImageSecond
        (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.toCommGroupSchemeOver d
        (cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C) (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)).val := rfl

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigherFirst_as_second_image
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigherSecond_as_second_image
