import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedSections
import RequestProject.Vasiu.NativeCyclicMiddleMatrixVaryingSpanComparisonGroupIso

/-! Varying-factor comparison transports source-weighted images literally.
The target expressions retain e,d,C; no equality to target ordered labels
is inferred from subgroup equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (h : e*d = e'*d') (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (hu:=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (A:=A) (B:=B) (hb:=hb)
local notation "q2" => cyclicMiddleMatrixCompositeHom R0 W e' d' N he' hd' hu2 A B hb2 C'

variable (hspan : (middleMatrixKernelCoefficientSpan e d N C.val).map
  (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h).symm) =
    middleMatrixKernelCoefficientSpan e' d' N C'.val)
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "K" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C'))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

local notation "r" => q2
local notation "c" => cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_image
    (U : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    ((projectiveCommGroupScheme W).cyclicImageFirst (H) q U).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicImageFirst (K) r U).val := by
  change (schemeHomOverToOverHom U ≫ q).left ≫ Iso.hom (c) =
    (schemeHomOverToOverHom U ≫ r).left
  simp only [Over.comp_left, Category.assoc,
    cyclicMiddleMatrixVaryingSpanComparisonIso_projection]

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_degree_image
    (U : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (H) d q U).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (K) d r U).val := by
  change (((schemeHomOverToOverHom U)^d) ≫ q).left ≫ Iso.hom (c) =
    (((schemeHomOverToOverHom U)^d) ≫ r).left
  simp only [Over.comp_left, Category.assoc,
    cyclicMiddleMatrixVaryingSpanComparisonIso_projection]

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_higher_first :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicImageFirst (K) r
        (cyclicMiddleMatrixSourceLift W e d N A B C)).val := by
  rw [cyclicMiddleMatrixHigherFirst_eq_image]
  exact cyclicMiddleMatrixVaryingSpanComparisonIso_image R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan _

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_higher_second :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (K) d r
        (cyclicMiddleMatrixSourceSecondLift W e d N A B C)).val := by
  rw [cyclicMiddleMatrixHigherSecond_eq_image]
  exact cyclicMiddleMatrixVaryingSpanComparisonIso_degree_image R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan _

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_marked_first :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).first.val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicImageFirst (K) r
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
          (cyclicMiddleMatrixSourceLift W e d N A B C))).val := by
  rw [cyclicMiddleMatrixMarkedFirst_eq_image]
  exact cyclicMiddleMatrixVaryingSpanComparisonIso_image R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan _

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_marked_second :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).second.val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (K) d r
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
          (cyclicMiddleMatrixSourceSecondLift W e d N A B C))).val := by
  rw [cyclicMiddleMatrixMarkedSecond_eq_image]
  exact cyclicMiddleMatrixVaryingSpanComparisonIso_degree_image R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_higher_second
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_marked_second
