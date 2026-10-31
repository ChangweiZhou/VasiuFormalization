import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIsoClassifier

/-! Carrier-alignment receiver for the actual two-stage source comparison.
Over-morphism equalities are constructed while all source objects and the
isomorphism remain abstract, avoiding concrete group-object normalization
at applications. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W V : WeierstrassCurve R) [W.IsElliptic] [V.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2≤e) (hd : 2≤d)
variable (hu : IsUnit ((e*(3*(d*N)):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme V).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A' B')
variable (E : Grp.mk (projectiveCommGroupScheme W).overObj ≅ Grp.mk (projectiveCommGroupScheme V).overObj)
variable (hA : A.val ≫ E.hom.hom.hom.left = A'.val)
variable (hB : B.val ≫ E.hom.hom.hom.left = B'.val)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "JW" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C
local notation "JV" => cyclicMiddleMatrixSecondFamily R0 V e d N he hd hu A' B' hb' C
local notation "UW" => cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C
local notation "VW" => cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C
local notation "UV" => cyclicMiddleMatrixHigherFirst R0 V e d N he hd hu A' B' hb' C
local notation "VV" => cyclicMiddleMatrixHigherSecond R0 V e d N he hd hu A' B' hb' C

include hA hB in
 theorem cyclicMiddleMatrixSourceCarrier_classifier :
    classifierAlgHom R0 (JW) = classifierAlgHom R0 (JV) := by
  have hAO : schemeHomOverToOverHom A ≫ E.hom.hom.hom = schemeHomOverToOverHom A' := by
    apply Over.OverMorphism.ext
    exact hA
  have hBO : schemeHomOverToOverHom B ≫ E.hom.hom.hom = schemeHomOverToOverHom B' := by
    apply Over.OverMorphism.ext
    exact hB
  exact cyclicMiddleMatrixSourceIso_classifier R0 W V e d N he hd hu A B A' B' hb hb' E hAO hBO C

include hA hB in
 theorem cyclicMiddleMatrixSourceCarrier_projected_first :
    (classifierProjectedSection R0 (JW) UW).val =
      (classifierProjectedSection R0 (JV) UV).val := by
  have hAO : schemeHomOverToOverHom A ≫ E.hom.hom.hom = schemeHomOverToOverHom A' := by
    apply Over.OverMorphism.ext
    exact hA
  have hBO : schemeHomOverToOverHom B ≫ E.hom.hom.hom = schemeHomOverToOverHom B' := by
    apply Over.OverMorphism.ext
    exact hB
  exact cyclicMiddleMatrixSourceIso_projected_first R0 W V e d N he hd hu A B A' B' hb hb' E hAO hBO C

include hA hB in
 theorem cyclicMiddleMatrixSourceCarrier_projected_second :
    (classifierProjectedSection R0 (JW) VW).val =
      (classifierProjectedSection R0 (JV) VV).val := by
  have hAO : schemeHomOverToOverHom A ≫ E.hom.hom.hom = schemeHomOverToOverHom A' := by
    apply Over.OverMorphism.ext
    exact hA
  have hBO : schemeHomOverToOverHom B ≫ E.hom.hom.hom = schemeHomOverToOverHom B' := by
    apply Over.OverMorphism.ext
    exact hB
  exact cyclicMiddleMatrixSourceIso_projected_second R0 W V e d N he hd hu A B A' B' hb hb' E hAO hBO C

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceCarrier_classifier
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceCarrier_projected_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceCarrier_projected_second
