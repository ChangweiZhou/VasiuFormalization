import RequestProject.Vasiu.NativeCyclicMiddleMatrixImageDefinitions
import RequestProject.Vasiu.NativeCyclicMiddleMatrixInputOverHoms
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeGeometry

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

theorem cyclicMiddleMatrixHigherFirst_as_composite_image :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C).val =
      ((schemeHomOverToOverHom (cyclicMiddleMatrixSourceLift W e d N A B C))).left ≫ (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  rw [cyclicMiddleMatrixHigherFirst_as_second_image]
  change ((schemeHomOverToOverHom (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)) ≫
    cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C).left = _
  rw [cyclicMiddleMatrixNativeFirst_overHom]
  simp only [← MonObj.pow_comp, ← pow_mul, Over.comp_left, Category.assoc]
  rw [cyclicMiddleMatrixCompositeHom_left, cyclicMiddleMatrixFirstHom_left]
  simp only [classifierNativeGroupIso_hom_left, Category.assoc]

theorem cyclicMiddleMatrixHigherSecond_as_composite_image :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C).val =
      ((schemeHomOverToOverHom (cyclicMiddleMatrixSourceSecondLift W e d N A B C))^d).left ≫ (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left := by
  rw [cyclicMiddleMatrixHigherSecond_as_second_image]
  change (((schemeHomOverToOverHom (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C))^d) ≫
    cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C).left = _
  rw [cyclicMiddleMatrixNativeSecond_overHom]
  simp only [← MonObj.pow_comp, ← pow_mul, Over.comp_left, Category.assoc]
  rw [cyclicMiddleMatrixCompositeHom_left, cyclicMiddleMatrixFirstHom_left]
  simp only [classifierNativeGroupIso_hom_left, Category.assoc]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigherFirst_as_composite_image
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixHigherSecond_as_composite_image
