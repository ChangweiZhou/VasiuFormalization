import RequestProject.Vasiu.NativeCyclicNestedDegreeComparisonGroupIso
import RequestProject.Vasiu.NativeCyclicNestedDegreeHigherImages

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

@[reassoc] theorem cyclicNestedDegreeComparisonIso_higher_first :
    (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb).val ≫
      (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom =
    (cyclicNestedDegreeDirectHigherFirst W e d N he hd hu A B hb).val := by
  rw [cyclicNestedDegreeHigherFirst_as_composite_image, Category.assoc,
    cyclicNestedDegreeComparisonIso_composite_projection]
  change ((schemeHomOverToOverHom A)).left ≫ (cyclicNestedDegreeDirectHom W e d N he hd hu A B hb).left =
    (((schemeHomOverToOverHom A)) ≫ cyclicNestedDegreeDirectHom W e d N he hd hu A B hb).left
  rfl

@[reassoc] theorem cyclicNestedDegreeComparisonIso_higher_second :
    (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb).val ≫
      (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb).hom =
    (cyclicNestedDegreeDirectHigherSecond W e d N he hd hu A B hb).val := by
  rw [cyclicNestedDegreeHigherSecond_as_composite_image, Category.assoc,
    cyclicNestedDegreeComparisonIso_composite_projection]
  change ((schemeHomOverToOverHom B)^(e*d)).left ≫ (cyclicNestedDegreeDirectHom W e d N he hd hu A B hb).left =
    (((schemeHomOverToOverHom B)^(e*d)) ≫ cyclicNestedDegreeDirectHom W e d N he hd hu A B hb).left
  rfl

end VasiuICM.WeierstrassCubic
