import RequestProject.Vasiu.NativeCyclicNestedDegreeImageDefinitions
import RequestProject.Vasiu.NativeCyclicNestedDegreeInputOverHoms
import RequestProject.Vasiu.NativeCyclicNestedDegreeCompositeGeometry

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

theorem cyclicNestedDegreeHigherFirst_as_composite_image :
    (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb).val =
      ((schemeHomOverToOverHom A)).left ≫ (cyclicNestedDegreeCompositeHom R0 W e d N he hd hu A B hb).left := by
  rw [cyclicNestedDegreeHigherFirst_as_second_image]
  change ((schemeHomOverToOverHom (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)) ≫
    cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb).left = _
  rw [cyclicNestedDegreeNativeFirst_overHom]
  simp only [← MonObj.pow_comp, ← pow_mul, Over.comp_left, Category.assoc]
  rw [cyclicNestedDegreeCompositeHom_left, cyclicNestedDegreeFirstHom_left]
  simp only [classifierNativeGroupIso_hom_left, Category.assoc]

theorem cyclicNestedDegreeHigherSecond_as_composite_image :
    (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb).val =
      ((schemeHomOverToOverHom B)^(e*d)).left ≫ (cyclicNestedDegreeCompositeHom R0 W e d N he hd hu A B hb).left := by
  rw [cyclicNestedDegreeHigherSecond_as_second_image]
  change (((schemeHomOverToOverHom (cyclicNestedDegreeNativeSecond R0 W e d N he hu A B hb))^d) ≫
    cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb).left = _
  rw [cyclicNestedDegreeNativeSecond_overHom]
  simp only [← MonObj.pow_comp, ← pow_mul, Over.comp_left, Category.assoc]
  rw [cyclicNestedDegreeCompositeHom_left, cyclicNestedDegreeFirstHom_left]
  simp only [classifierNativeGroupIso_hom_left, Category.assoc]

end VasiuICM.WeierstrassCubic
