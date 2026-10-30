import RequestProject.Vasiu.NativeCyclicNestedDegreeComparisonHigher
import RequestProject.Vasiu.PointedLowerSectionReadback
import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport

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

@[reassoc] theorem cyclicNestedDegreeComparisonIso_marked_first :
    (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).first.val ≫ (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom =
      (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).first.val := by
  let G := (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver
  let H := (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.toCommGroupSchemeOver
  let E := cyclicNestedDegreeComparisonGroupIso R0 W e d N he hd hu A B hb
  have ho : (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom ≫ H.hom = G.hom := by
    rw [← cyclicNestedDegreeComparisonGroupIso_hom_left]
    exact E.hom.hom.hom.w
  have hz : G.one ≫ (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom = H.one := by
    rw [← cyclicNestedDegreeComparisonGroupIso_hom_left]
    exact congrArg (fun z => z.left) (IsMonHom.one_hom E.hom.hom.hom)
  have hh := (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.pointed_lowerSection_readback H
    (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom ho hz
    (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb) (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).first
    (cyclicNestedDegreeDirectHigherFirst W e d N he hd hu A B hb) N
    (cyclicNestedDegreeHigher_lower_first R0 W e d N he hd hu A B hb)
    (cyclicNestedDegreeComparisonIso_higher_first R0 W e d N he hd hu A B hb)
  rw [cyclicNestedDegreeDirectHigher_lower_first] at hh
  exact hh

@[reassoc] theorem cyclicNestedDegreeComparisonIso_marked_second :
    (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).second.val ≫ (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom =
      (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).second.val := by
  let G := (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver
  let H := (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.toCommGroupSchemeOver
  let E := cyclicNestedDegreeComparisonGroupIso R0 W e d N he hd hu A B hb
  have ho : (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom ≫ H.hom = G.hom := by
    rw [← cyclicNestedDegreeComparisonGroupIso_hom_left]
    exact E.hom.hom.hom.w
  have hz : G.one ≫ (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom = H.one := by
    rw [← cyclicNestedDegreeComparisonGroupIso_hom_left]
    exact congrArg (fun z => z.left) (IsMonHom.one_hom E.hom.hom.hom)
  have hh := (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.pointed_lowerSection_readback H
    (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom ho hz
    (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb) (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).second
    (cyclicNestedDegreeDirectHigherSecond W e d N he hd hu A B hb) N
    (cyclicNestedDegreeHigher_lower_second R0 W e d N he hd hu A B hb)
    (cyclicNestedDegreeComparisonIso_higher_second R0 W e d N he hd hu A B hb)
  rw [cyclicNestedDegreeDirectHigher_lower_second] at hh
  exact hh

end VasiuICM.WeierstrassCubic
