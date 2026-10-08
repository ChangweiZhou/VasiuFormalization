import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionAssociativity
import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionUnitLaws
import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionInverseLaws
import RequestProject.Crystalline.GroupSchemeOver

/-! # The constructed elliptic cubic as an actual commutative group scheme

The carrier, addition, origin and inverse are the genuine projective maps.
Every law is supplied by the checked geometric construction. This consumes
the existing group-object bridge, so later torsion constructions can use the
same intrinsic curve rather than a separately transported split algebra.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

def projectiveCommGroupScheme : CommGroupSchemeOver (Spec (CommRingCat.of A)) where
  carrier := projectiveScheme W
  hom := structureMorphism W
  mul := projectiveAddition W
  one := yOriginSection W
  inv := projectiveNegation W
  mul_hom := projectiveAddition_over W
  one_hom := yOriginSection_over W
  inv_hom := projectiveNegation_over W
  one_mul := by
    exact leftOriginPair_addition W
  mul_one := by
    have h : sectionOneLift (structureMorphism W) (yOriginSection W)
        (yOriginSection_over W) = rightOriginPair W := by
      apply pullback.hom_ext <;>
        simp only [sectionOneLift, pullback.lift_fst, pullback.lift_snd,
          rightOriginPair_fst, rightOriginPair_snd]
    rw [h]
    exact rightOriginPair_addition W
  mul_assoc := by
    exact projectiveAddition_associative W
  inv_mul_cancel := by
    have h : invLeftLift (structureMorphism W) (projectiveNegation W)
        (projectiveNegation_over W) = projectiveOppositeInversePair W := by
      apply pullback.hom_ext <;>
        simp only [invLeftLift, pullback.lift_fst, pullback.lift_snd,
          projectiveOppositeInversePair_fst, projectiveOppositeInversePair_snd]
    rw [h]
    exact projectiveOppositeInversePair_addition W
  mul_inv_cancel := by
    exact projectiveInversePair_addition W
  mul_comm := projectivePairSwap_addition W

@[simp] theorem projectiveCommGroupScheme_carrier :
    (projectiveCommGroupScheme W).carrier = projectiveScheme W := rfl

@[simp] theorem projectiveCommGroupScheme_mul :
    (projectiveCommGroupScheme W).mul = projectiveAddition W := rfl

@[simp] theorem projectiveCommGroupScheme_inv :
    (projectiveCommGroupScheme W).inv = projectiveNegation W := rfl

end VasiuICM.WeierstrassCubic
