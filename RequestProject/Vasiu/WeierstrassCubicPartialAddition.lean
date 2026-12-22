import RequestProject.Vasiu.WeierstrassCubicTangentSecantIntersection
import Mathlib.AlgebraicGeometry.Gluing

/-! # Partial addition on the secant/tangent union

The domain is defined to be the union of the images of the accepted secant and
tangent-neighborhood open immersions in the original cubic's relative square.
The original chart schemes cover this particular open subscheme, and their sum
morphisms glue there using the accepted categorical intersection.

All constructions hold over arbitrary commutative rings. This file makes no
claim that the union is the whole relative square, or that a global addition
law or group law has been constructed.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The defined open union of the two accepted chart images. -/
def secantTangentUnion :
    (pullback (structureMorphism W) (structureMorphism W)).Opens :=
  (secantOpenInclusion W).opensRange ⊔ (tangentNeighborhoodOpenInclusion W).opensRange

/-- The actual open subscheme on which this partial addition is defined. -/
def secantTangentUnionScheme : Scheme := (secantTangentUnion W).toScheme

/-- Inclusion of the defined partial-addition domain in the relative square. -/
def secantTangentUnionInclusion :
    secantTangentUnionScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  (secantTangentUnion W).ι

instance secantTangentUnionInclusion_isOpenImmersion :
    IsOpenImmersion (secantTangentUnionInclusion W) := by
  dsimp only [secantTangentUnionInclusion]
  infer_instance

/-- The domain has exactly the two accepted chart images as its underlying union. -/
theorem secantTangentUnionInclusion_range :
    Set.range (secantTangentUnionInclusion W) =
      Set.range (secantOpenInclusion W) ∪
        Set.range (tangentNeighborhoodOpenInclusion W) := by
  change Set.range (secantTangentUnion W).ι = _
  rw [Scheme.Opens.range_ι]
  simp only [secantTangentUnion, TopologicalSpace.Opens.coe_sup, Scheme.Hom.coe_opensRange]

/-- The original secant chart, with codomain restricted to the defined union. -/
def secantToUnion : secantScheme W ⟶ secantTangentUnionScheme W :=
  IsOpenImmersion.lift (secantTangentUnionInclusion W) (secantOpenInclusion W) (by
    rw [secantTangentUnionInclusion_range]
    exact Set.subset_union_left)

/-- The original tangent-neighborhood chart, with codomain restricted to the union. -/
def tangentNeighborhoodToUnion :
    tangentNeighborhoodScheme W ⟶ secantTangentUnionScheme W :=
  IsOpenImmersion.lift (secantTangentUnionInclusion W)
    (tangentNeighborhoodOpenInclusion W) (by
      rw [secantTangentUnionInclusion_range]
      exact Set.subset_union_right)

@[reassoc] theorem secantToUnion_open :
    secantToUnion W ≫ secantTangentUnionInclusion W = secantOpenInclusion W := by
  exact IsOpenImmersion.lift_fac _ _ _

@[reassoc] theorem tangentNeighborhoodToUnion_open :
    tangentNeighborhoodToUnion W ≫ secantTangentUnionInclusion W =
      tangentNeighborhoodOpenInclusion W := by
  exact IsOpenImmersion.lift_fac _ _ _

instance secantToUnion_isOpenImmersion : IsOpenImmersion (secantToUnion W) := by
  haveI : IsOpenImmersion (secantToUnion W ≫ secantTangentUnionInclusion W) := by
    rw [secantToUnion_open]
    infer_instance
  exact IsOpenImmersion.of_comp (secantToUnion W) (secantTangentUnionInclusion W)

instance tangentNeighborhoodToUnion_isOpenImmersion :
    IsOpenImmersion (tangentNeighborhoodToUnion W) := by
  haveI : IsOpenImmersion
      (tangentNeighborhoodToUnion W ≫ secantTangentUnionInclusion W) := by
    rw [tangentNeighborhoodToUnion_open]
    infer_instance
  exact IsOpenImmersion.of_comp (tangentNeighborhoodToUnion W)
    (secantTangentUnionInclusion W)

/- The cover uses the original chart schemes, not replacements isomorphic to
their open images. Thus the restriction identities below are literal. -/
private def partialAdditionChart : Bool → Scheme
  | false => secantScheme W
  | true => tangentNeighborhoodScheme W

private def partialAdditionChartInclusion :
    (i : Bool) → partialAdditionChart W i ⟶ secantTangentUnionScheme W
  | false => secantToUnion W
  | true => tangentNeighborhoodToUnion W

private def partialAdditionCover : (secantTangentUnionScheme W).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (partialAdditionChart W) (partialAdditionChartInclusion W)
    (by
      intro x
      have hx : x.1 ∈ secantTangentUnion W := x.2
      change x.1 ∈ Set.range (secantOpenInclusion W) ∪
        Set.range (tangentNeighborhoodOpenInclusion W) at hx
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · refine ⟨false, y, ?_⟩
        change secantToUnion W y = x
        apply (secantTangentUnionInclusion W).isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, secantToUnion_open]
        exact hy
      · refine ⟨true, y, ?_⟩
        change tangentNeighborhoodToUnion W y = x
        apply (secantTangentUnionInclusion W).isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, tangentNeighborhoodToUnion_open]
        exact hy)
    (by
      intro i
      cases i <;> dsimp only [partialAdditionChartInclusion] <;> infer_instance)

private def partialAdditionChartSum :
    (i : Bool) → partialAdditionChart W i ⟶ projectiveScheme W
  | false => secantSum W
  | true => tangentNeighborhoodSum W

/- Agreement on any common source follows from the accepted overlap's actual
pullback property. No caller-supplied gluing or coverage statement is used. -/
private theorem partialAddition_agrees_of_comp_eq {Q : Scheme}
    (a : Q ⟶ secantScheme W) (b : Q ⟶ tangentNeighborhoodScheme W)
    (h : a ≫ secantOpenInclusion W = b ≫ tangentNeighborhoodOpenInclusion W) :
    a ≫ secantSum W = b ≫ tangentNeighborhoodSum W := by
  let H := tangentSecantOverlap_isPullback W
  calc
    a ≫ secantSum W =
        (H.lift a b h ≫ tangentSecantOverlapToSecant W) ≫ secantSum W := by
      rw [IsPullback.lift_fst]
    _ = (H.lift a b h ≫ tangentSecantOverlapToTangent W) ≫
        tangentNeighborhoodSum W := by
      simp only [Category.assoc, tangentNeighborhoodSum_agrees_secantSum]
    _ = b ≫ tangentNeighborhoodSum W := by
      rw [IsPullback.lift_snd]

private theorem partialAdditionChartSum_compatible (i j : Bool) :
    pullback.fst (partialAdditionChartInclusion W i) (partialAdditionChartInclusion W j) ≫
        partialAdditionChartSum W i =
      pullback.snd (partialAdditionChartInclusion W i) (partialAdditionChartInclusion W j) ≫
        partialAdditionChartSum W j := by
  cases i <;> cases j
  · change pullback.fst (secantToUnion W) (secantToUnion W) ≫ secantSum W =
      pullback.snd (secantToUnion W) (secantToUnion W) ≫ secantSum W
    have h : pullback.fst (secantToUnion W) (secantToUnion W) =
        pullback.snd (secantToUnion W) (secantToUnion W) :=
      (cancel_mono (secantToUnion W)).1
        (pullback.condition (f := secantToUnion W) (g := secantToUnion W))
    rw [h]
  · change pullback.fst (secantToUnion W) (tangentNeighborhoodToUnion W) ≫ secantSum W =
      pullback.snd (secantToUnion W) (tangentNeighborhoodToUnion W) ≫
        tangentNeighborhoodSum W
    apply partialAddition_agrees_of_comp_eq W
    simpa only [Category.assoc, secantToUnion_open, tangentNeighborhoodToUnion_open] using!
      congrArg (fun k => k ≫ secantTangentUnionInclusion W)
        (pullback.condition (f := secantToUnion W) (g := tangentNeighborhoodToUnion W))
  · change pullback.fst (tangentNeighborhoodToUnion W) (secantToUnion W) ≫
        tangentNeighborhoodSum W =
      pullback.snd (tangentNeighborhoodToUnion W) (secantToUnion W) ≫ secantSum W
    symm
    apply partialAddition_agrees_of_comp_eq W
    simpa only [Category.assoc, secantToUnion_open, tangentNeighborhoodToUnion_open] using!
      congrArg (fun k => k ≫ secantTangentUnionInclusion W)
        (pullback.condition (f := tangentNeighborhoodToUnion W) (g := secantToUnion W)).symm
  · change pullback.fst (tangentNeighborhoodToUnion W) (tangentNeighborhoodToUnion W) ≫
        tangentNeighborhoodSum W =
      pullback.snd (tangentNeighborhoodToUnion W) (tangentNeighborhoodToUnion W) ≫
        tangentNeighborhoodSum W
    have h : pullback.fst (tangentNeighborhoodToUnion W) (tangentNeighborhoodToUnion W) =
        pullback.snd (tangentNeighborhoodToUnion W) (tangentNeighborhoodToUnion W) :=
      (cancel_mono (tangentNeighborhoodToUnion W)).1
        (pullback.condition (f := tangentNeighborhoodToUnion W)
          (g := tangentNeighborhoodToUnion W))
    rw [h]

/-- Partial addition on exactly the defined secant/tangent open union. -/
def secantTangentSum : secantTangentUnionScheme W ⟶ projectiveScheme W :=
  (partialAdditionCover W).glueMorphisms (partialAdditionChartSum W)
    (partialAdditionChartSum_compatible W)

/-- The glued morphism restricts literally to the accepted secant sum. -/
@[reassoc] theorem secantToUnion_sum :
    secantToUnion W ≫ secantTangentSum W = secantSum W := by
  exact (partialAdditionCover W).ι_glueMorphisms (partialAdditionChartSum W)
    (partialAdditionChartSum_compatible W) false

/-- The glued morphism restricts literally to the accepted tangent-neighborhood sum. -/
@[reassoc] theorem tangentNeighborhoodToUnion_sum :
    tangentNeighborhoodToUnion W ≫ secantTangentSum W = tangentNeighborhoodSum W := by
  exact (partialAdditionCover W).ι_glueMorphisms (partialAdditionChartSum W)
    (partialAdditionChartSum_compatible W) true

/-- This partial addition is a morphism over the original coefficient scheme. -/
@[reassoc] theorem secantTangentSum_over :
    secantTangentSum W ≫ structureMorphism W =
      secantTangentUnionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  apply (partialAdditionCover W).hom_ext
  intro i
  cases i
  · change secantToUnion W ≫ (secantTangentSum W ≫ structureMorphism W) =
      secantToUnion W ≫ (secantTangentUnionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
    simpa only [← Category.assoc, secantToUnion_sum, secantToUnion_open] using! secantSum_over W
  · change tangentNeighborhoodToUnion W ≫ (secantTangentSum W ≫ structureMorphism W) =
      tangentNeighborhoodToUnion W ≫ (secantTangentUnionInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W)
    simpa only [← Category.assoc, tangentNeighborhoodToUnion_sum,
      tangentNeighborhoodToUnion_open] using tangentNeighborhoodSum_over W

/-- The two literal chart restrictions determine the morphism on this union uniquely. -/
theorem secantTangentSum_unique (f : secantTangentUnionScheme W ⟶ projectiveScheme W)
    (hS : secantToUnion W ≫ f = secantSum W)
    (hT : tangentNeighborhoodToUnion W ≫ f = tangentNeighborhoodSum W) :
    f = secantTangentSum W := by
  apply (partialAdditionCover W).hom_ext
  intro i
  cases i
  · change secantToUnion W ≫ f = secantToUnion W ≫ secantTangentSum W
    rw [hS, secantToUnion_sum]
  · change tangentNeighborhoodToUnion W ≫ f =
      tangentNeighborhoodToUnion W ≫ secantTangentSum W
    rw [hT, tangentNeighborhoodToUnion_sum]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.secantTangentUnion
#print axioms VasiuICM.WeierstrassCubic.secantTangentUnionScheme
#print axioms VasiuICM.WeierstrassCubic.secantTangentUnionInclusion
#print axioms VasiuICM.WeierstrassCubic.secantTangentUnionInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.secantTangentUnionInclusion_range
#print axioms VasiuICM.WeierstrassCubic.secantToUnion
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion
#print axioms VasiuICM.WeierstrassCubic.secantToUnion_open
#print axioms VasiuICM.WeierstrassCubic.secantToUnion_open_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion_open
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion_open_assoc
#print axioms VasiuICM.WeierstrassCubic.secantToUnion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.secantTangentSum
#print axioms VasiuICM.WeierstrassCubic.secantToUnion_sum
#print axioms VasiuICM.WeierstrassCubic.secantToUnion_sum_assoc
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion_sum
#print axioms VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion_sum_assoc
#print axioms VasiuICM.WeierstrassCubic.secantTangentSum_over
#print axioms VasiuICM.WeierstrassCubic.secantTangentSum_over_assoc
#print axioms VasiuICM.WeierstrassCubic.secantTangentSum_unique
