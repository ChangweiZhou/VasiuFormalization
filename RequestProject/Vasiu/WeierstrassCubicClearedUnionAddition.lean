import RequestProject.Vasiu.WeierstrassCubicClearedUnionAgreement

/-! # One addition morphism on the four actual cleared charts

Glue the two accepted Y/Z-union morphisms using their proved equality on the
canonical pullback. The domain is exactly the union of the four actual chart
images in the relative square. The construction works over every commutative
coefficient ring, and does not assert that this open is the whole square.

-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The union of the two actual cleared Y/Z domains. -/
def clearedAdditionOpen :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  TwoOpenUnion.unionOpen
    (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W)

def clearedAdditionScheme : Scheme := (clearedAdditionOpen W).toScheme

def clearedAdditionInclusion : clearedAdditionScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (clearedAdditionOpen W).ι

instance clearedAdditionInclusion_isOpenImmersion :
    IsOpenImmersion (clearedAdditionInclusion W) := by
  dsimp only [clearedAdditionInclusion]
  infer_instance

/-- The precise domain is the union of the two existing pairwise domains. -/
theorem clearedAdditionOpen_eq :
    clearedAdditionOpen W = clearedSecantYZUnionOpen W ⊔ clearedTangentYZUnionOpen W := by
  simp only [clearedAdditionOpen, TwoOpenUnion.unionOpen,
    clearedSecantYZUnionInclusion, clearedTangentYZUnionInclusion,
    Scheme.Opens.opensRange_ι]

/-- The precise domain is the union of the four named chart images. -/
theorem clearedAdditionOpen_eq_four :
    clearedAdditionOpen W =
      ((clearedSecantYOpenInclusion W).opensRange ⊔ (secantOpenInclusion W).opensRange) ⊔
      ((clearedTangentYOpenInclusion W).opensRange ⊔
        (tangentNeighborhoodOpenInclusion W).opensRange) := by
  rw [clearedAdditionOpen_eq]
  rfl

def clearedSecantYZToAddition : clearedSecantYZUnionScheme W ⟶ clearedAdditionScheme W :=
  TwoOpenUnion.inl (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W)

def clearedTangentYZToAddition : clearedTangentYZUnionScheme W ⟶ clearedAdditionScheme W :=
  TwoOpenUnion.inr (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W)

instance clearedSecantYZToAddition_isOpenImmersion :
    IsOpenImmersion (clearedSecantYZToAddition W) := by
  dsimp only [clearedSecantYZToAddition]
  infer_instance

instance clearedTangentYZToAddition_isOpenImmersion :
    IsOpenImmersion (clearedTangentYZToAddition W) := by
  dsimp only [clearedTangentYZToAddition]
  infer_instance

@[reassoc (attr := simp)]
theorem clearedSecantYZToAddition_inclusion :
    clearedSecantYZToAddition W ≫ clearedAdditionInclusion W =
      clearedSecantYZUnionInclusion W :=
  TwoOpenUnion.inl_ι _ _

@[reassoc (attr := simp)]
theorem clearedTangentYZToAddition_inclusion :
    clearedTangentYZToAddition W ≫ clearedAdditionInclusion W =
      clearedTangentYZUnionInclusion W :=
  TwoOpenUnion.inr_ι _ _

/-- The single morphism obtained from the actual compatible cleared charts. -/
def clearedAdditionSum : clearedAdditionScheme W ⟶ projectiveScheme W :=
  TwoOpenUnion.glue
    (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W)
    (IsPullback.of_hasPullback _ _)
    (clearedSecantYZUnionSum W) (clearedTangentYZUnionSum W)
    (clearedYZUnions_agree W)

@[reassoc (attr := simp)]
theorem clearedSecantYZToAddition_sum :
    clearedSecantYZToAddition W ≫ clearedAdditionSum W = clearedSecantYZUnionSum W :=
  TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem clearedTangentYZToAddition_sum :
    clearedTangentYZToAddition W ≫ clearedAdditionSum W = clearedTangentYZUnionSum W :=
  TwoOpenUnion.inr_glue _ _ _ _ _ _

def clearedSecantYToAddition : clearedSecantYScheme W ⟶ clearedAdditionScheme W :=
  clearedSecantYToYZUnion W ≫ clearedSecantYZToAddition W

def secantToClearedAddition : secantScheme W ⟶ clearedAdditionScheme W :=
  secantToClearedYZUnion W ≫ clearedSecantYZToAddition W

def clearedTangentYToAddition : clearedTangentYScheme W ⟶ clearedAdditionScheme W :=
  clearedTangentYToYZUnion W ≫ clearedTangentYZToAddition W

def tangentToClearedAddition : tangentNeighborhoodScheme W ⟶ clearedAdditionScheme W :=
  tangentToClearedYZUnion W ≫ clearedTangentYZToAddition W

@[reassoc (attr := simp)]
theorem clearedSecantYToAddition_inclusion :
    clearedSecantYToAddition W ≫ clearedAdditionInclusion W =
      clearedSecantYOpenInclusion W := by
  simp only [clearedSecantYToAddition, Category.assoc,
    clearedSecantYZToAddition_inclusion, clearedSecantYToYZUnion_inclusion]

@[reassoc (attr := simp)]
theorem secantToClearedAddition_inclusion :
    secantToClearedAddition W ≫ clearedAdditionInclusion W = secantOpenInclusion W := by
  simp only [secantToClearedAddition, Category.assoc,
    clearedSecantYZToAddition_inclusion, secantToClearedYZUnion_inclusion]

@[reassoc (attr := simp)]
theorem clearedTangentYToAddition_inclusion :
    clearedTangentYToAddition W ≫ clearedAdditionInclusion W =
      clearedTangentYOpenInclusion W := by
  simp only [clearedTangentYToAddition, Category.assoc,
    clearedTangentYZToAddition_inclusion, clearedTangentYToYZUnion_inclusion]

@[reassoc (attr := simp)]
theorem tangentToClearedAddition_inclusion :
    tangentToClearedAddition W ≫ clearedAdditionInclusion W =
      tangentNeighborhoodOpenInclusion W := by
  simp only [tangentToClearedAddition, Category.assoc,
    clearedTangentYZToAddition_inclusion, tangentToClearedYZUnion_inclusion]

@[reassoc (attr := simp)]
theorem clearedSecantYToAddition_sum :
    clearedSecantYToAddition W ≫ clearedAdditionSum W = clearedSecantYSum W := by
  simp only [clearedSecantYToAddition, Category.assoc,
    clearedSecantYZToAddition_sum, clearedSecantYToYZUnion_sum]

@[reassoc (attr := simp)]
theorem secantToClearedAddition_sum :
    secantToClearedAddition W ≫ clearedAdditionSum W = secantSum W := by
  simp only [secantToClearedAddition, Category.assoc,
    clearedSecantYZToAddition_sum, secantToClearedYZUnion_sum]

@[reassoc (attr := simp)]
theorem clearedTangentYToAddition_sum :
    clearedTangentYToAddition W ≫ clearedAdditionSum W = clearedTangentYSum W := by
  simp only [clearedTangentYToAddition, Category.assoc,
    clearedTangentYZToAddition_sum, clearedTangentYToYZUnion_sum]

@[reassoc (attr := simp)]
theorem tangentToClearedAddition_sum :
    tangentToClearedAddition W ≫ clearedAdditionSum W = tangentNeighborhoodSum W := by
  simp only [tangentToClearedAddition, Category.assoc,
    clearedTangentYZToAddition_sum, tangentToClearedYZUnion_sum]

/-- The glued addition morphism is over the original coefficient scheme. -/
@[reassoc]
theorem clearedAdditionSum_over :
    clearedAdditionSum W ≫ structureMorphism W =
      clearedAdditionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W :=
  TwoOpenUnion.glue_over _ _ _ _ _ _ (structureMorphism W)
    (pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
    (clearedSecantYZUnionSum_over W) (clearedTangentYZUnionSum_over W)

/-- The two existing pairwise sums determine the enlarged morphism uniquely. -/
theorem clearedAdditionSum_unique (f : clearedAdditionScheme W ⟶ projectiveScheme W)
    (hs : clearedSecantYZToAddition W ≫ f = clearedSecantYZUnionSum W)
    (ht : clearedTangentYZToAddition W ≫ f = clearedTangentYZUnionSum W) :
    f = clearedAdditionSum W :=
  TwoOpenUnion.glue_unique _ _ _ _ _ _ f hs ht

/-- Equivalently, the four actual chart formulas determine the morphism. -/
theorem clearedAdditionSum_unique_charts (f : clearedAdditionScheme W ⟶ projectiveScheme W)
    (hsy : clearedSecantYToAddition W ≫ f = clearedSecantYSum W)
    (hsz : secantToClearedAddition W ≫ f = secantSum W)
    (hty : clearedTangentYToAddition W ≫ f = clearedTangentYSum W)
    (htz : tangentToClearedAddition W ≫ f = tangentNeighborhoodSum W) :
    f = clearedAdditionSum W := by
  apply clearedAdditionSum_unique W f
  · apply clearedSecantYZUnionSum_unique W (clearedSecantYZToAddition W ≫ f)
    · simpa only [clearedSecantYToAddition, Category.assoc] using! hsy
    · simpa only [secantToClearedAddition, Category.assoc] using! hsz
  · apply clearedTangentYZUnionSum_unique W (clearedTangentYZToAddition W ≫ f)
    · simpa only [clearedTangentYToAddition, Category.assoc] using! hty
    · simpa only [tangentToClearedAddition, Category.assoc] using! htz

end VasiuICM.WeierstrassCubic
