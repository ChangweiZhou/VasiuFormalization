import RequestProject.Vasiu.NativeCyclicNestedDegreeHigherSections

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

theorem cyclicNestedDegreeHigherFirst_as_second_image :
    (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb).val =
      ((projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).cyclicImageFirst
        (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver
        (cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb) (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)).val := rfl

theorem cyclicNestedDegreeHigherSecond_as_second_image :
    (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb).val =
      ((projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).cyclicDegreeImageSecond
        (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver d
        (cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb) (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb)).val := rfl

end VasiuICM.WeierstrassCubic
