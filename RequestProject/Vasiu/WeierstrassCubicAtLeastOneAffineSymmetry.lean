import RequestProject.Vasiu.WeierstrassCubicAtLeastOneAffineAddition

/-! # Symmetry of addition on the actual one-affine input domain -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

@[reassoc (attr := simp)] theorem projectivePairSwap_involutive :
    projectivePairSwap W ≫ projectivePairSwap W = 𝟙 _ := by
  apply pullback.hom_ext <;> simp only [Category.assoc, projectivePairSwap,
    pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, Category.id_comp]

def firstProjectiveToSecond : firstProjectiveAdditionScheme W ⟶
    secondProjectiveAdditionScheme W := inv (secondProjectiveToFirst W)

@[reassoc (attr := simp)] theorem firstProjectiveToSecond_toFirst :
    firstProjectiveToSecond W ≫ secondProjectiveToFirst W = 𝟙 _ :=
  IsIso.inv_hom_id _

@[reassoc (attr := simp)] theorem secondProjectiveToFirst_toSecond :
    secondProjectiveToFirst W ≫ firstProjectiveToSecond W = 𝟙 _ :=
  IsIso.hom_inv_id _

@[reassoc] theorem firstProjectiveToSecond_inclusion :
    firstProjectiveToSecond W ≫ secondProjectiveAdditionInclusion W =
      firstProjectiveAdditionInclusion W ≫ projectivePairSwap W := by
  apply (cancel_epi (secondProjectiveToFirst W)).mp
  calc
    secondProjectiveToFirst W ≫ (firstProjectiveToSecond W ≫ secondProjectiveAdditionInclusion W)
        = secondProjectiveAdditionInclusion W := by
          rw [← Category.assoc, secondProjectiveToFirst_toSecond, Category.id_comp]
    _ = secondProjectiveAdditionInclusion W ≫ (projectivePairSwap W ≫ projectivePairSwap W) := by simp
    _ = secondProjectiveToFirst W ≫ (firstProjectiveAdditionInclusion W ≫ projectivePairSwap W) := by
          exact (secondProjectiveToFirst_inclusion_assoc W (projectivePairSwap W)).symm

private theorem oneAffineSwap_compatible :
    affinePairToFirstProjective W ≫
        (firstProjectiveToSecond W ≫ secondProjectiveToAtLeastOneAffine W) =
      affinePairToSecondProjective W ≫
        (secondProjectiveToFirst W ≫ firstProjectiveToAtLeastOneAffine W) := by
  apply (cancel_mono (atLeastOneAffineAdditionInclusion W)).mp
  simp only [Category.assoc, secondProjectiveToAtLeastOneAffine_inclusion,
    firstProjectiveToAtLeastOneAffine_inclusion, firstProjectiveToSecond_inclusion,
    secondProjectiveToFirst_inclusion, affinePairToFirstProjective_inclusion_assoc,
    affinePairToSecondProjective_inclusion_assoc]

def atLeastOneAffineSwap : atLeastOneAffineAdditionScheme W ⟶ atLeastOneAffineAdditionScheme W :=
  TwoOpenUnion.glue (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)
    (projectiveAdditionDomains_isPullback W)
    (firstProjectiveToSecond W ≫ secondProjectiveToAtLeastOneAffine W)
    (secondProjectiveToFirst W ≫ firstProjectiveToAtLeastOneAffine W)
    (oneAffineSwap_compatible W)

@[reassoc (attr := simp)] theorem atLeastOneAffineSwap_first :
    firstProjectiveToAtLeastOneAffine W ≫ atLeastOneAffineSwap W =
      firstProjectiveToSecond W ≫ secondProjectiveToAtLeastOneAffine W :=
  TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc (attr := simp)] theorem atLeastOneAffineSwap_second :
    secondProjectiveToAtLeastOneAffine W ≫ atLeastOneAffineSwap W =
      secondProjectiveToFirst W ≫ firstProjectiveToAtLeastOneAffine W :=
  TwoOpenUnion.inr_glue _ _ _ _ _ _

@[reassoc] theorem atLeastOneAffineSwap_inclusion :
    atLeastOneAffineSwap W ≫ atLeastOneAffineAdditionInclusion W =
      atLeastOneAffineAdditionInclusion W ≫ projectivePairSwap W := by
  apply TwoOpenUnion.glue_over _ _ _ _ _ _
  · rw [Category.assoc, secondProjectiveToAtLeastOneAffine_inclusion,
      firstProjectiveToSecond_inclusion]
  · rw [Category.assoc, firstProjectiveToAtLeastOneAffine_inclusion,
      secondProjectiveToFirst_inclusion]

@[reassoc (attr := simp)] theorem atLeastOneAffineSwap_involutive :
    atLeastOneAffineSwap W ≫ atLeastOneAffineSwap W = 𝟙 _ := by
  apply (cancel_mono (atLeastOneAffineAdditionInclusion W)).mp
  simp only [Category.assoc, atLeastOneAffineSwap_inclusion,
    atLeastOneAffineSwap_inclusion_assoc, projectivePairSwap_involutive,
    Category.comp_id, Category.id_comp]

def atLeastOneAffineSwapIso : atLeastOneAffineAdditionScheme W ≅ atLeastOneAffineAdditionScheme W where
  hom := atLeastOneAffineSwap W
  inv := atLeastOneAffineSwap W
  hom_inv_id := atLeastOneAffineSwap_involutive W
  inv_hom_id := atLeastOneAffineSwap_involutive W

variable [W.IsElliptic]
@[reassoc] theorem atLeastOneAffineSwap_sum :
    atLeastOneAffineSwap W ≫ atLeastOneAffineAdditionSum W = atLeastOneAffineAdditionSum W := by
  apply atLeastOneAffineAdditionSum_unique
  · rw [← Category.assoc, atLeastOneAffineSwap_first, Category.assoc,
      atLeastOneAffineAdditionSum_second, secondProjectiveAdditionSum,
      ← Category.assoc, firstProjectiveToSecond_toFirst, Category.id_comp]
  · rw [← Category.assoc, atLeastOneAffineSwap_second, Category.assoc,
      atLeastOneAffineAdditionSum_first]
    rfl
end VasiuICM.WeierstrassCubic
