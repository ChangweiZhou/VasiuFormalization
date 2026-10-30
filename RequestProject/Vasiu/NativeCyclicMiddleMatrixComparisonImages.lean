import RequestProject.Vasiu.NativeCyclicMiddleMatrixWeightedSections
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSpanComparisonGroupIso

/-! The actual comparison transports images of the SAME original source
sections. Applied to ordered output labels it retains C, not C'. Thus kernel
equality alone does not assert equality of the two ordered markings. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (hCC : middleMatrixKernelCoefficientSpan e d N C.val = middleMatrixKernelCoefficientSpan e d N C'.val)
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "K" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C'))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C
local notation "r" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C'
local notation "c" => cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC

theorem cyclicMiddleMatrixSpanComparisonIso_image
    (U : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    ((projectiveCommGroupScheme W).cyclicImageFirst (H) q U).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicImageFirst (K) r U).val := by
  change (schemeHomOverToOverHom U ≫ q).left ≫ Iso.hom (c) =
    (schemeHomOverToOverHom U ≫ r).left
  simp only [Over.comp_left, Category.assoc,
    cyclicMiddleMatrixSpanComparisonIso_projection]

theorem cyclicMiddleMatrixSpanComparisonIso_degree_image
    (U : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (H) d q U).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (K) d r U).val := by
  change (((schemeHomOverToOverHom U)^d) ≫ q).left ≫ Iso.hom (c) =
    (((schemeHomOverToOverHom U)^d) ≫ r).left
  simp only [Over.comp_left, Category.assoc,
    cyclicMiddleMatrixSpanComparisonIso_projection]

theorem cyclicMiddleMatrixSpanComparisonIso_higher_first :
    (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicImageFirst (K) r
        (cyclicMiddleMatrixSourceLift W e d N A B C)).val := by
  rw [cyclicMiddleMatrixHigherFirst_eq_image]
  exact cyclicMiddleMatrixSpanComparisonIso_image R0 W e d N he hd hu A B hb C C' hCC _

theorem cyclicMiddleMatrixSpanComparisonIso_higher_second :
    (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C).val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (K) d r
        (cyclicMiddleMatrixSourceSecondLift W e d N A B C)).val := by
  rw [cyclicMiddleMatrixHigherSecond_eq_image]
  exact cyclicMiddleMatrixSpanComparisonIso_degree_image R0 W e d N he hd hu A B hb C C' hCC _

theorem cyclicMiddleMatrixSpanComparisonIso_marked_first :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).first.val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicImageFirst (K) r
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
          (cyclicMiddleMatrixSourceLift W e d N A B C))).val := by
  rw [cyclicMiddleMatrixMarkedFirst_eq_image]
  exact cyclicMiddleMatrixSpanComparisonIso_image R0 W e d N he hd hu A B hb C C' hCC _

theorem cyclicMiddleMatrixSpanComparisonIso_marked_second :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).second.val ≫ Iso.hom (c) =
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (K) d r
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
          (cyclicMiddleMatrixSourceSecondLift W e d N A B C))).val := by
  rw [cyclicMiddleMatrixMarkedSecond_eq_image]
  exact cyclicMiddleMatrixSpanComparisonIso_degree_image R0 W e d N he hd hu A B hb C C' hCC _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_higher_second
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_marked_second
