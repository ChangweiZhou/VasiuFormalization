import RequestProject.Vasiu.WeierstrassCubicSecondProjectiveAddition
import RequestProject.Vasiu.WeierstrassCubicAffineCommutativity

/-! # Addition wherever at least one input is affine

Glue the two checked projective-input domains over their genuine affine-pair
intersection. The compatibility proof uses the checked commutativity theorem
for the existing complete affine-pair addition, with no extra hypothesis.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def atLeastOneAffineAdditionOpen :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  TwoOpenUnion.unionOpen (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)

/-- The precise domain in the original relative projective square. -/
theorem atLeastOneAffineAdditionOpen_eq :
    atLeastOneAffineAdditionOpen W =
      (pullback.fst (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange) ⊔
      (pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange) := by
  simp only [atLeastOneAffineAdditionOpen, TwoOpenUnion.unionOpen,
    firstProjectiveAdditionInclusion, secondProjectiveAdditionInclusion,
    Scheme.Opens.opensRange_ι, firstProjectiveAdditionOpen_eq_secondAffine,
    secondProjectiveAdditionOpen_eq_firstAffine]
  exact sup_comm _ _

def atLeastOneAffineAdditionScheme : Scheme := (atLeastOneAffineAdditionOpen W).toScheme

def atLeastOneAffineAdditionInclusion : atLeastOneAffineAdditionScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) := (atLeastOneAffineAdditionOpen W).ι

instance atLeastOneAffineAdditionInclusion_isOpenImmersion :
    IsOpenImmersion (atLeastOneAffineAdditionInclusion W) := by
  dsimp only [atLeastOneAffineAdditionInclusion]
  infer_instance

def firstProjectiveToAtLeastOneAffine : firstProjectiveAdditionScheme W ⟶
    atLeastOneAffineAdditionScheme W :=
  TwoOpenUnion.inl (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)

def secondProjectiveToAtLeastOneAffine : secondProjectiveAdditionScheme W ⟶
    atLeastOneAffineAdditionScheme W :=
  TwoOpenUnion.inr (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)

@[reassoc (attr := simp)] theorem firstProjectiveToAtLeastOneAffine_inclusion :
    firstProjectiveToAtLeastOneAffine W ≫ atLeastOneAffineAdditionInclusion W =
      firstProjectiveAdditionInclusion W := TwoOpenUnion.inl_ι _ _

@[reassoc (attr := simp)] theorem secondProjectiveToAtLeastOneAffine_inclusion :
    secondProjectiveToAtLeastOneAffine W ≫ atLeastOneAffineAdditionInclusion W =
      secondProjectiveAdditionInclusion W := TwoOpenUnion.inr_ι _ _

def affinePairToAtLeastOneAffine : Spec (CommRingCat.of (SecantPairRing W)) ⟶
    atLeastOneAffineAdditionScheme W :=
  affinePairToFirstProjective W ≫ firstProjectiveToAtLeastOneAffine W

theorem affinePairToAtLeastOneAffine_fromSecond :
    affinePairToAtLeastOneAffine W =
      affinePairToSecondProjective W ≫ secondProjectiveToAtLeastOneAffine W := by
  apply (cancel_mono (atLeastOneAffineAdditionInclusion W)).mp
  simp only [affinePairToAtLeastOneAffine, Category.assoc,
    firstProjectiveToAtLeastOneAffine_inclusion, secondProjectiveToAtLeastOneAffine_inclusion,
    affinePairToFirstProjective_inclusion, affinePairToSecondProjective_inclusion]

variable [W.IsElliptic]

/-- Compatibility follows from the checked affine commutativity result. -/
theorem projectiveAdditionDomains_sum_agree :
    affinePairToFirstProjective W ≫ firstProjectiveAdditionSum W =
      affinePairToSecondProjective W ≫ secondProjectiveAdditionSum W := by
  rw [firstProjectiveAdditionSum_ZZ, secondProjectiveAdditionSum_ZZ_swapped, affinePairSwap_sum]

def atLeastOneAffineAdditionSum : atLeastOneAffineAdditionScheme W ⟶ projectiveScheme W :=
  TwoOpenUnion.glue (firstProjectiveAdditionInclusion W) (secondProjectiveAdditionInclusion W)
    (projectiveAdditionDomains_isPullback W)
    (firstProjectiveAdditionSum W) (secondProjectiveAdditionSum W)
    (projectiveAdditionDomains_sum_agree W)

@[reassoc (attr := simp)] theorem atLeastOneAffineAdditionSum_first :
    firstProjectiveToAtLeastOneAffine W ≫ atLeastOneAffineAdditionSum W =
      firstProjectiveAdditionSum W := TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc (attr := simp)] theorem atLeastOneAffineAdditionSum_second :
    secondProjectiveToAtLeastOneAffine W ≫ atLeastOneAffineAdditionSum W =
      secondProjectiveAdditionSum W := TwoOpenUnion.inr_glue _ _ _ _ _ _

@[reassoc] theorem atLeastOneAffineAdditionSum_affine :
    affinePairToAtLeastOneAffine W ≫ atLeastOneAffineAdditionSum W = affinePairSum W := by
  rw [affinePairToAtLeastOneAffine, Category.assoc,
    atLeastOneAffineAdditionSum_first, firstProjectiveAdditionSum_ZZ]

@[reassoc] theorem atLeastOneAffineAdditionSum_over :
    atLeastOneAffineAdditionSum W ≫ structureMorphism W =
      atLeastOneAffineAdditionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W :=
  TwoOpenUnion.glue_over _ _ _ _ _ _ (structureMorphism W)
    (pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
    (firstProjectiveAdditionSum_over W) (secondProjectiveAdditionSum_over W)

theorem atLeastOneAffineAdditionSum_unique
    (f : atLeastOneAffineAdditionScheme W ⟶ projectiveScheme W)
    (hfirst : firstProjectiveToAtLeastOneAffine W ≫ f = firstProjectiveAdditionSum W)
    (hsecond : secondProjectiveToAtLeastOneAffine W ≫ f = secondProjectiveAdditionSum W) :
    f = atLeastOneAffineAdditionSum W :=
  TwoOpenUnion.glue_unique _ _ _ _ _ _ f hfirst hsecond

end VasiuICM.WeierstrassCubic
