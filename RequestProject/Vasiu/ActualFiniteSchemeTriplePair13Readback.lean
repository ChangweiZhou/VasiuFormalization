import RequestProject.Reuse.GroundRouteReadback
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair13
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


/-- The pair-13 comparison restricted to the actual triple has the two
canonical patch-only original-source readbacks. -/
theorem schemeTriplePair13Iso_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫
      (W.schemeTriplePair13Iso D a b c).hom = W.schemeTripleThirdOriginalMap D a b c := by
  let r := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c)
    (ActualTripleSource.fullPair13 R i P s a b c)
    (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c)
  have hr : r ≫ (A.baseChange (uPair a c)).hom =
      (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullPair13 R i P s a b c := by
    simpa only [r, AbelianSchemeCore.baseChange_hom, CommGroupSchemeOver.baseChange_hom]
      using (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c)
        (ActualTripleSource.fullPair13 R i P s a b c)
        (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c)).over
  have hgLeft : (r ≫ W.schemePatchPairLeftOriginalMap D a c) ≫
      pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a c) =
      ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullProjection R i P s D.stage a b c) ≫
        ActualTripleSource.stagePair13 R i P s D.stage a b c := by
    rw [Category.assoc, W.schemePatchPairLeftOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc, schemePairFullMap] using!
      congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
        (ActualTripleSource.pair13_full_square R i P s D.stage a b c).symm
  have hgRight : (r ≫ W.schemePatchPairRightOriginalMap D a c) ≫
      pullback.snd (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
        (W.schemePairRightBase D a c) =
      ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullProjection R i P s D.stage a b c) ≫
        ActualTripleSource.stagePair13 R i P s D.stage a b c := by
    rw [Category.assoc, W.schemePatchPairRightOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc, schemePairFullMap] using!
      congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
        (ActualTripleSource.pair13_full_square R i P s D.stage a b c).symm
  apply LiteralNormalizedOverlap.readback
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
    (W.schemePairLeftBase D a c) (W.schemePairRightBase D a c)
    (ActualTripleSource.stagePair13 R i P s D.stage a b c)
    (ActualTripleSource.stageFirst R i P s D.stage a b c)
    (ActualTripleSource.stageThird R i P s D.stage a b c)
    (by simpa only [schemePairLeftBase, ActualTripleSource.stageFirst] using!
      (ActualTripleSource.stage_first_routes R i P s D.stage a b c).symm) rfl
    (W.schemeCanonicalPairIso D a c) (W.schemeCanonicalPairIso_ground D a c)
    (r ≫ W.schemePatchPairLeftOriginalMap D a c)
    (r ≫ W.schemePatchPairRightOriginalMap D a c)
    ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
      ActualTripleSource.fullProjection R i P s D.stage a b c)
    hgLeft hgRight
  · simpa only [Category.assoc] using!
      congrArg (fun f => r ≫ f) (W.schemeCanonicalPairIso_patch_readback D a c)
  · apply literalDoublePullback_fst_eq (M a).model.hom
      (W.schemePatchBaseMap D a) (W.schemePairLeftBase D a c)
      (ActualTripleSource.stageFirst R i P s D.stage a b c)
    · have hcomp := originalRestriction_comp A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c) (uP a)
        (ActualTripleSource.fullPair13 R i P s a b c)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s c))))
        (ActualTripleSource.fullFirst R i P s a b c)
        (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c)
        (hleft a c)
        (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) (by simpa only [ActualTripleSource.fullFirst] using!
          (ActualTripleSource.full_first_routes R i P s a b c).symm)
      simpa only [Category.assoc, r,
        W.schemePatchPairLeftOriginalMap_original,
        W.schemeTripleFirstOriginalMap_original] using
        congrArg (fun f => f ≫ (M a).originalMap) hcomp
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairLeftOriginalMap D a c)
        (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (W.schemePairLeftBase D a c))
        (W.schemeTripleFirstOriginalMap D a b c)
        (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (ActualTripleSource.stageFirst R i P s D.stage a b c))
        ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
          ActualTripleSource.fullProjection R i P s D.stage a b c)
        (ActualTripleSource.stagePair13 R i P s D.stage a b c)
        (W.schemePairLeftBase D a c)
        (ActualTripleSource.stageFirst R i P s D.stage a b c)
        hgLeft (W.schemeTripleFirstOriginalMap_ground D a b c)
        (by simpa only [schemePairLeftBase, ActualTripleSource.stageFirst] using!
      (ActualTripleSource.stage_first_routes R i P s D.stage a b c).symm)
  · apply literalDoublePullback_fst_eq (M c).model.hom
      (W.schemePatchBaseMap D c) (W.schemePairRightBase D a c)
      (ActualTripleSource.stageThird R i P s D.stage a b c)
    · have hcomp := originalRestriction_comp A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c) (uP c)
        (ActualTripleSource.fullPair13 R i P s a b c)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s c))))
        (ActualTripleSource.fullThird R i P s a b c)
        (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c)
        (hright a c)
        (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c) rfl
      simpa only [Category.assoc, r,
        W.schemePatchPairRightOriginalMap_original,
        W.schemeTripleThirdOriginalMap_original] using
        congrArg (fun f => f ≫ (M c).originalMap) hcomp
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairRightOriginalMap D a c)
        (pullback.snd (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
          (W.schemePairRightBase D a c))
        (W.schemeTripleThirdOriginalMap D a b c)
        (pullback.snd (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
          (ActualTripleSource.stageThird R i P s D.stage a b c))
        ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
          ActualTripleSource.fullProjection R i P s D.stage a b c)
        (ActualTripleSource.stagePair13 R i P s D.stage a b c)
        (W.schemePairRightBase D a c)
        (ActualTripleSource.stageThird R i P s D.stage a b c)
        hgRight (W.schemeTripleThirdOriginalMap_ground D a b c)
        rfl
  · exact (W.schemeTripleFirstOriginalMap_ground D a b c).symm
  · exact (W.schemeTripleThirdOriginalMap_ground D a b c).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTriplePair13Iso_readback
