import RequestProject.Vasiu.TwoOpenUnionGluing
import RequestProject.Vasiu.WeierstrassCubicClearedYZChosenIntersections

/-! # Cleared addition maps on the actual Y/Z unions

For each of the secant and tangent formulas, glue its cleared Y morphism and
its denominator-chart morphism on the union of their actual open images in
the relative square of the original cubic. Compatibility is supplied by the
proved morphism equalities on the chosen Y/Z intersections.

The coefficient ring is arbitrary. No assertion is made that either union,
or the union of both pairs, covers the relative square. These constructions
do not assert a global addition morphism or any group-law identities.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The union of the actual cleared secant Y and denominator-chart opens. -/
def clearedSecantYZUnionOpen :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  TwoOpenUnion.unionOpen (clearedSecantYOpenInclusion W) (secantOpenInclusion W)

/-- The union of the actual cleared tangent Y and denominator-chart opens. -/
def clearedTangentYZUnionOpen :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  TwoOpenUnion.unionOpen
    (clearedTangentYOpenInclusion W) (tangentNeighborhoodOpenInclusion W)

def clearedSecantYZUnionScheme : Scheme := (clearedSecantYZUnionOpen W).toScheme

def clearedTangentYZUnionScheme : Scheme := (clearedTangentYZUnionOpen W).toScheme

def clearedSecantYZUnionInclusion : clearedSecantYZUnionScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (clearedSecantYZUnionOpen W).ι

def clearedTangentYZUnionInclusion : clearedTangentYZUnionScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  (clearedTangentYZUnionOpen W).ι

instance clearedSecantYZUnionInclusion_isOpenImmersion :
    IsOpenImmersion (clearedSecantYZUnionInclusion W) := by
  dsimp only [clearedSecantYZUnionInclusion]
  infer_instance

instance clearedTangentYZUnionInclusion_isOpenImmersion :
    IsOpenImmersion (clearedTangentYZUnionInclusion W) := by
  dsimp only [clearedTangentYZUnionInclusion]
  infer_instance

def clearedSecantYToYZUnion : clearedSecantYScheme W ⟶ clearedSecantYZUnionScheme W :=
  TwoOpenUnion.inl (clearedSecantYOpenInclusion W) (secantOpenInclusion W)

def secantToClearedYZUnion : secantScheme W ⟶ clearedSecantYZUnionScheme W :=
  TwoOpenUnion.inr (clearedSecantYOpenInclusion W) (secantOpenInclusion W)

def clearedTangentYToYZUnion : clearedTangentYScheme W ⟶ clearedTangentYZUnionScheme W :=
  TwoOpenUnion.inl (clearedTangentYOpenInclusion W) (tangentNeighborhoodOpenInclusion W)

def tangentToClearedYZUnion :
    tangentNeighborhoodScheme W ⟶ clearedTangentYZUnionScheme W :=
  TwoOpenUnion.inr (clearedTangentYOpenInclusion W) (tangentNeighborhoodOpenInclusion W)

instance clearedSecantYToYZUnion_isOpenImmersion :
    IsOpenImmersion (clearedSecantYToYZUnion W) := by
  dsimp only [clearedSecantYToYZUnion]
  infer_instance

instance secantToClearedYZUnion_isOpenImmersion :
    IsOpenImmersion (secantToClearedYZUnion W) := by
  dsimp only [secantToClearedYZUnion]
  infer_instance

instance clearedTangentYToYZUnion_isOpenImmersion :
    IsOpenImmersion (clearedTangentYToYZUnion W) := by
  dsimp only [clearedTangentYToYZUnion]
  infer_instance

instance tangentToClearedYZUnion_isOpenImmersion :
    IsOpenImmersion (tangentToClearedYZUnion W) := by
  dsimp only [tangentToClearedYZUnion]
  infer_instance

@[reassoc (attr := simp)]
theorem clearedSecantYToYZUnion_inclusion :
    clearedSecantYToYZUnion W ≫ clearedSecantYZUnionInclusion W =
      clearedSecantYOpenInclusion W :=
  TwoOpenUnion.inl_ι _ _

@[reassoc (attr := simp)]
theorem secantToClearedYZUnion_inclusion :
    secantToClearedYZUnion W ≫ clearedSecantYZUnionInclusion W = secantOpenInclusion W :=
  TwoOpenUnion.inr_ι _ _

@[reassoc (attr := simp)]
theorem clearedTangentYToYZUnion_inclusion :
    clearedTangentYToYZUnion W ≫ clearedTangentYZUnionInclusion W =
      clearedTangentYOpenInclusion W :=
  TwoOpenUnion.inl_ι _ _

@[reassoc (attr := simp)]
theorem tangentToClearedYZUnion_inclusion :
    tangentToClearedYZUnion W ≫ clearedTangentYZUnionInclusion W =
      tangentNeighborhoodOpenInclusion W :=
  TwoOpenUnion.inr_ι _ _

/-- The secant formula glued on its actual Y/Z union. -/
def clearedSecantYZUnionSum : clearedSecantYZUnionScheme W ⟶ projectiveScheme W :=
  TwoOpenUnion.glue (clearedSecantYOpenInclusion W) (secantOpenInclusion W)
    (clearedSecantYZOverlap_isPullback W) (clearedSecantYSum W) (secantSum W)
    (clearedSecantYZOverlap_sum W)

/-- The tangent formula glued on its actual Y/Z union. -/
def clearedTangentYZUnionSum : clearedTangentYZUnionScheme W ⟶ projectiveScheme W :=
  TwoOpenUnion.glue (clearedTangentYOpenInclusion W) (tangentNeighborhoodOpenInclusion W)
    (clearedTangentYZOverlap_isPullback W) (clearedTangentYSum W) (tangentNeighborhoodSum W)
    (clearedTangentYZOverlap_sum W)

@[reassoc (attr := simp)]
theorem clearedSecantYToYZUnion_sum :
    clearedSecantYToYZUnion W ≫ clearedSecantYZUnionSum W = clearedSecantYSum W :=
  TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem secantToClearedYZUnion_sum :
    secantToClearedYZUnion W ≫ clearedSecantYZUnionSum W = secantSum W :=
  TwoOpenUnion.inr_glue _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem clearedTangentYToYZUnion_sum :
    clearedTangentYToYZUnion W ≫ clearedTangentYZUnionSum W = clearedTangentYSum W :=
  TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem tangentToClearedYZUnion_sum :
    tangentToClearedYZUnion W ≫ clearedTangentYZUnionSum W = tangentNeighborhoodSum W :=
  TwoOpenUnion.inr_glue _ _ _ _ _ _

@[reassoc]
theorem clearedSecantYZUnionSum_over :
    clearedSecantYZUnionSum W ≫ structureMorphism W =
      clearedSecantYZUnionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W :=
  TwoOpenUnion.glue_over _ _ _ _ _ _ (structureMorphism W)
    (pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
    (clearedSecantYSum_over W) (secantSum_over W)

@[reassoc]
theorem clearedTangentYZUnionSum_over :
    clearedTangentYZUnionSum W ≫ structureMorphism W =
      clearedTangentYZUnionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W :=
  TwoOpenUnion.glue_over _ _ _ _ _ _ (structureMorphism W)
    (pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
    (clearedTangentYSum_over W) (tangentNeighborhoodSum_over W)

/-- The secant union morphism is uniquely determined by its actual charts. -/
theorem clearedSecantYZUnionSum_unique (f : clearedSecantYZUnionScheme W ⟶ projectiveScheme W)
    (hy : clearedSecantYToYZUnion W ≫ f = clearedSecantYSum W)
    (hz : secantToClearedYZUnion W ≫ f = secantSum W) :
    f = clearedSecantYZUnionSum W :=
  TwoOpenUnion.glue_unique _ _ _ _ _ _ f hy hz

/-- The tangent union morphism is uniquely determined by its actual charts. -/
theorem clearedTangentYZUnionSum_unique (f : clearedTangentYZUnionScheme W ⟶ projectiveScheme W)
    (hy : clearedTangentYToYZUnion W ≫ f = clearedTangentYSum W)
    (hz : tangentToClearedYZUnion W ≫ f = tangentNeighborhoodSum W) :
    f = clearedTangentYZUnionSum W :=
  TwoOpenUnion.glue_unique _ _ _ _ _ _ f hy hz

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZUnionSum
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZUnionSum
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYToYZUnion_sum
#print axioms VasiuICM.WeierstrassCubic.secantToClearedYZUnion_sum
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYToYZUnion_sum
#print axioms VasiuICM.WeierstrassCubic.tangentToClearedYZUnion_sum
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZUnionSum_over
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZUnionSum_over
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYZUnionSum_unique
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYZUnionSum_unique
