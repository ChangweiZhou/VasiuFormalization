import RequestProject.Reuse.GroundRouteReadback
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair23
import RequestProject.Vasiu.ActualFiniteSchemeTripleReadbacks
import RequestProject.Reuse.LiteralDoublePullbackReadback
import RequestProject.Reuse.LiteralSchemeOverlapReadback

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {P : Type} [Fintype P] {s : P → actualStageRing R i}
  {U : Scheme} {A : AbelianSchemeCore U}
  {uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U}
  {uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U}
  {hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b}
  {hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b}
  {M : ∀ a, ActualLocalizedAbelianModel R i (s a) (A.baseChange (uP a))}
namespace ActualFinitePairWitnesses
variable (W : ActualFinitePairWitnesses R i P s A uP uPair hleft hright M)
  (D : W.CommonStage)


/-- The pair-23 comparison restricted to the actual triple has the two
canonical patch-only original-source readbacks. -/
theorem schemeTriplePair23Iso_readback (a b c : P) :
    W.schemeTripleSecondOriginalMap D a b c ≫
      (W.schemeTriplePair23Iso D a b c).hom = W.schemeTripleThirdOriginalMap D a b c := by
  let r := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair b c)
    (ActualTripleSource.fullPair23 R i P s a b c)
    (ActualTripleSource.uTriple_pair23 R i P s uP uPair hleft hright a b c)
  have hr : r ≫ (A.baseChange (uPair b c)).hom =
      (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullPair23 R i P s a b c := by
    simpa only [r, AbelianSchemeCore.baseChange_hom, CommGroupSchemeOver.baseChange_hom]
      using (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair b c)
        (ActualTripleSource.fullPair23 R i P s a b c)
        (ActualTripleSource.uTriple_pair23 R i P s uP uPair hleft hright a b c)).over
  have hgLeft : (r ≫ W.schemePatchPairLeftOriginalMap D b c) ≫
      pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
        (W.schemePairLeftBase D b c) =
      ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullProjection R i P s D.stage a b c) ≫
        ActualTripleSource.stagePair23 R i P s D.stage a b c := by
    rw [Category.assoc, W.schemePatchPairLeftOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc, schemePairFullMap] using!
      congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
        (ActualTripleSource.pair23_full_square R i P s D.stage a b c).symm
  have hgRight : (r ≫ W.schemePatchPairRightOriginalMap D b c) ≫
      pullback.snd (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
        (W.schemePairRightBase D b c) =
      ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullProjection R i P s D.stage a b c) ≫
        ActualTripleSource.stagePair23 R i P s D.stage a b c := by
    rw [Category.assoc, W.schemePatchPairRightOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc, schemePairFullMap] using!
      congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
        (ActualTripleSource.pair23_full_square R i P s D.stage a b c).symm
  apply LiteralNormalizedOverlap.readback
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
    (W.schemePairLeftBase D b c) (W.schemePairRightBase D b c)
    (ActualTripleSource.stagePair23 R i P s D.stage a b c)
    (ActualTripleSource.stageSecond R i P s D.stage a b c)
    (ActualTripleSource.stageThird R i P s D.stage a b c)
    (by simpa only [schemePairLeftBase, ActualTripleSource.stageSecond] using!
      (ActualTripleSource.stage_second_routes R i P s D.stage a b c).symm) (by simpa only [schemePairRightBase, ActualTripleSource.stageThird] using!
      (ActualTripleSource.stage_third_routes R i P s D.stage a b c).symm)
    (W.schemeCanonicalPairIso D b c) (W.schemeCanonicalPairIso_ground D b c)
    (r ≫ W.schemePatchPairLeftOriginalMap D b c)
    (r ≫ W.schemePatchPairRightOriginalMap D b c)
    ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
      ActualTripleSource.fullProjection R i P s D.stage a b c)
    hgLeft hgRight
  · simpa only [Category.assoc] using!
      congrArg (fun f => r ≫ f) (W.schemeCanonicalPairIso_patch_readback D b c)
  · apply literalDoublePullback_fst_eq (M b).model.hom
      (W.schemePatchBaseMap D b) (W.schemePairLeftBase D b c)
      (ActualTripleSource.stageSecond R i P s D.stage a b c)
    · have hcomp := originalRestriction_comp A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair b c) (uP b)
        (ActualTripleSource.fullPair23 R i P s a b c)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s b) (s c))))
        (ActualTripleSource.fullSecond R i P s a b c)
        (ActualTripleSource.uTriple_pair23 R i P s uP uPair hleft hright a b c)
        (hleft b c)
        (ActualTripleSource.uTriple_second R i P s uP uPair hright a b c) (by simpa only [ActualTripleSource.fullSecond] using!
          (ActualTripleSource.full_second_routes R i P s a b c).symm)
      simpa only [Category.assoc, r,
        W.schemePatchPairLeftOriginalMap_original,
        W.schemeTripleSecondOriginalMap_original] using
        congrArg (fun f => f ≫ (M b).originalMap) hcomp
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairLeftOriginalMap D b c)
        (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
          (W.schemePairLeftBase D b c))
        (W.schemeTripleSecondOriginalMap D a b c)
        (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
          (ActualTripleSource.stageSecond R i P s D.stage a b c))
        ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
          ActualTripleSource.fullProjection R i P s D.stage a b c)
        (ActualTripleSource.stagePair23 R i P s D.stage a b c)
        (W.schemePairLeftBase D b c)
        (ActualTripleSource.stageSecond R i P s D.stage a b c)
        hgLeft (W.schemeTripleSecondOriginalMap_ground D a b c)
        (by simpa only [schemePairLeftBase, ActualTripleSource.stageSecond] using!
      (ActualTripleSource.stage_second_routes R i P s D.stage a b c).symm)
  · apply literalDoublePullback_fst_eq (M c).model.hom
      (W.schemePatchBaseMap D c) (W.schemePairRightBase D b c)
      (ActualTripleSource.stageThird R i P s D.stage a b c)
    · have hcomp := originalRestriction_comp A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair b c) (uP c)
        (ActualTripleSource.fullPair23 R i P s a b c)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s b) (s c))))
        (ActualTripleSource.fullThird R i P s a b c)
        (ActualTripleSource.uTriple_pair23 R i P s uP uPair hleft hright a b c)
        (hright b c)
        (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c) (by simpa only [ActualTripleSource.fullThird] using!
          (ActualTripleSource.full_third_routes R i P s a b c).symm)
      simpa only [Category.assoc, r,
        W.schemePatchPairRightOriginalMap_original,
        W.schemeTripleThirdOriginalMap_original] using
        congrArg (fun f => f ≫ (M c).originalMap) hcomp
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairRightOriginalMap D b c)
        (pullback.snd (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
          (W.schemePairRightBase D b c))
        (W.schemeTripleThirdOriginalMap D a b c)
        (pullback.snd (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
          (ActualTripleSource.stageThird R i P s D.stage a b c))
        ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
          ActualTripleSource.fullProjection R i P s D.stage a b c)
        (ActualTripleSource.stagePair23 R i P s D.stage a b c)
        (W.schemePairRightBase D b c)
        (ActualTripleSource.stageThird R i P s D.stage a b c)
        hgRight (W.schemeTripleThirdOriginalMap_ground D a b c)
        (by simpa only [schemePairRightBase, ActualTripleSource.stageThird] using!
      (ActualTripleSource.stage_third_routes R i P s D.stage a b c).symm)
  · exact (W.schemeTripleSecondOriginalMap_ground D a b c).symm
  · exact (W.schemeTripleThirdOriginalMap_ground D a b c).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTriplePair23Iso_readback
