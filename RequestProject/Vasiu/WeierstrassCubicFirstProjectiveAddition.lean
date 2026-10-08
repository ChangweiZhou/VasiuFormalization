import RequestProject.Vasiu.WeierstrassCubicInputInfinityAttachment

/-! # Addition for a projective first input and an affine second input

Attach the complete Y×Z addition to the existing Z×Z addition using their
proved categorical D(v) overlap. The actual union is precisely the inverse
image of the affine Z chart under the second projection of the original
relative square.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def firstProjectiveAdditionOpen :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  TwoOpenUnion.unionOpen (inputInfinityPairOpenInclusion W) (affinePairOpenInclusion W)

/-- The first input can be anywhere on the original projective cubic. -/
theorem firstProjectiveAdditionOpen_eq_secondAffine :
    firstProjectiveAdditionOpen W =
      pullback.snd (structureMorphism W) (structureMorphism W) ⁻¹ᵁ
        (affineChartInclusion W).opensRange := by
  change (inputInfinityPairOpenInclusion W).opensRange ⊔
    (affinePairOpenInclusion W).opensRange = _
  rw [inputInfinityPairOpenInclusion_opensRange, affinePairOpenInclusion_opensRange,
    ← inf_sup_right, ← Scheme.Hom.preimage_sup, inputChartInclusions_sup_eq_top,
    Scheme.Hom.preimage_top, top_inf_eq]

def firstProjectiveAdditionScheme : Scheme := (firstProjectiveAdditionOpen W).toScheme

def firstProjectiveAdditionInclusion : firstProjectiveAdditionScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) := (firstProjectiveAdditionOpen W).ι

instance firstProjectiveAdditionInclusion_isOpenImmersion :
    IsOpenImmersion (firstProjectiveAdditionInclusion W) := by
  dsimp only [firstProjectiveAdditionInclusion]
  infer_instance

def inputInfinityToFirstProjective : Spec (CommRingCat.of (InputInfinityPairRing W)) ⟶
    firstProjectiveAdditionScheme W :=
  TwoOpenUnion.inl (inputInfinityPairOpenInclusion W) (affinePairOpenInclusion W)

def affinePairToFirstProjective : Spec (CommRingCat.of (SecantPairRing W)) ⟶
    firstProjectiveAdditionScheme W :=
  TwoOpenUnion.inr (inputInfinityPairOpenInclusion W) (affinePairOpenInclusion W)

@[reassoc (attr := simp)] theorem inputInfinityToFirstProjective_inclusion :
    inputInfinityToFirstProjective W ≫ firstProjectiveAdditionInclusion W =
      inputInfinityPairOpenInclusion W := TwoOpenUnion.inl_ι _ _

@[reassoc (attr := simp)] theorem affinePairToFirstProjective_inclusion :
    affinePairToFirstProjective W ≫ firstProjectiveAdditionInclusion W =
      affinePairOpenInclusion W := TwoOpenUnion.inr_ι _ _

variable [W.IsElliptic]

def firstProjectiveAdditionSum : firstProjectiveAdditionScheme W ⟶ projectiveScheme W :=
  TwoOpenUnion.glue (inputInfinityPairOpenInclusion W) (affinePairOpenInclusion W)
    (inputInfinityAffine_isPullback W) (inputInfinityPairSum W) (affinePairSum W)
    (inputInfinityAffine_attachment_sum W)

@[reassoc (attr := simp)] theorem firstProjectiveAdditionSum_YZ :
    inputInfinityToFirstProjective W ≫ firstProjectiveAdditionSum W = inputInfinityPairSum W :=
  TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc (attr := simp)] theorem firstProjectiveAdditionSum_ZZ :
    affinePairToFirstProjective W ≫ firstProjectiveAdditionSum W = affinePairSum W :=
  TwoOpenUnion.inr_glue _ _ _ _ _ _

/-- The attached morphism is over the unchanged original coefficient scheme. -/
@[reassoc] theorem firstProjectiveAdditionSum_over :
    firstProjectiveAdditionSum W ≫ structureMorphism W =
      firstProjectiveAdditionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  apply TwoOpenUnion.glue_over _ _ _ _ _ _ (structureMorphism W)
    (pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
  · exact (inputInfinityPairSum_over W).trans (inputInfinityPairOpenInclusion_toBase W).symm
  · exact affinePairSum_over W

theorem firstProjectiveAdditionSum_unique
    (f : firstProjectiveAdditionScheme W ⟶ projectiveScheme W)
    (hy : inputInfinityToFirstProjective W ≫ f = inputInfinityPairSum W)
    (hz : affinePairToFirstProjective W ≫ f = affinePairSum W) :
    f = firstProjectiveAdditionSum W :=
  TwoOpenUnion.glue_unique _ _ _ _ _ _ f hy hz

end VasiuICM.WeierstrassCubic
