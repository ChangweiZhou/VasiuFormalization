import RequestProject.Reuse.GroundRouteReadback
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair12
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


/-- The pair-12 comparison restricted to the actual triple has the two
canonical patch-only original-source readbacks. -/
theorem schemeTriplePair12Iso_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫
      (W.schemeTriplePair12Iso D a b c).hom = W.schemeTripleSecondOriginalMap D a b c := by
  let r := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b)
    (ActualTripleSource.fullPair12 R i P s a b c)
    (ActualTripleSource.uTriple_pair12 R i P s uPair a b c)
  have hr : r ≫ (A.baseChange (uPair a b)).hom =
      (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullPair12 R i P s a b c := by
    simpa only [r, AbelianSchemeCore.baseChange_hom, CommGroupSchemeOver.baseChange_hom]
      using (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b)
        (ActualTripleSource.fullPair12 R i P s a b c)
        (ActualTripleSource.uTriple_pair12 R i P s uPair a b c)).over
  have hgLeft : (r ≫ W.schemePatchPairLeftOriginalMap D a b) ≫
      pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a b) =
      ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullProjection R i P s D.stage a b c) ≫
        ActualTripleSource.stagePair12 R i P s D.stage a b c := by
    rw [Category.assoc, W.schemePatchPairLeftOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc, schemePairFullMap] using!
      congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
        (ActualTripleSource.pair12_full_square R i P s D.stage a b c).symm
  have hgRight : (r ≫ W.schemePatchPairRightOriginalMap D a b) ≫
      pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
        (W.schemePairRightBase D a b) =
      ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
        ActualTripleSource.fullProjection R i P s D.stage a b c) ≫
        ActualTripleSource.stagePair12 R i P s D.stage a b c := by
    rw [Category.assoc, W.schemePatchPairRightOriginalMap_ground,
      ← Category.assoc, hr]
    simpa only [Category.assoc, schemePairFullMap] using!
      congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
        (ActualTripleSource.pair12_full_square R i P s D.stage a b c).symm
  apply LiteralNormalizedOverlap.readback
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (W.schemePairLeftBase D a b) (W.schemePairRightBase D a b)
    (ActualTripleSource.stagePair12 R i P s D.stage a b c)
    (ActualTripleSource.stageFirst R i P s D.stage a b c)
    (ActualTripleSource.stageSecond R i P s D.stage a b c) rfl rfl
    (W.schemeCanonicalPairIso D a b) (W.schemeCanonicalPairIso_ground D a b)
    (r ≫ W.schemePatchPairLeftOriginalMap D a b)
    (r ≫ W.schemePatchPairRightOriginalMap D a b)
    ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
      ActualTripleSource.fullProjection R i P s D.stage a b c)
    hgLeft hgRight
  · simpa only [Category.assoc] using!
      congrArg (fun f => r ≫ f) (W.schemeCanonicalPairIso_patch_readback D a b)
  · apply literalDoublePullback_fst_eq (M a).model.hom
      (W.schemePatchBaseMap D a) (W.schemePairLeftBase D a b)
      (ActualTripleSource.stageFirst R i P s D.stage a b c)
    · have hcomp := originalRestriction_comp A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b) (uP a)
        (ActualTripleSource.fullPair12 R i P s a b c)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
        (ActualTripleSource.fullFirst R i P s a b c)
        (ActualTripleSource.uTriple_pair12 R i P s uPair a b c)
        (hleft a b)
        (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) rfl
      simpa only [Category.assoc, r,
        W.schemePatchPairLeftOriginalMap_original,
        W.schemeTripleFirstOriginalMap_original] using
        congrArg (fun f => f ≫ (M a).originalMap) hcomp
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairLeftOriginalMap D a b)
        (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (W.schemePairLeftBase D a b))
        (W.schemeTripleFirstOriginalMap D a b c)
        (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
          (ActualTripleSource.stageFirst R i P s D.stage a b c))
        ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
          ActualTripleSource.fullProjection R i P s D.stage a b c)
        (ActualTripleSource.stagePair12 R i P s D.stage a b c)
        (W.schemePairLeftBase D a b)
        (ActualTripleSource.stageFirst R i P s D.stage a b c)
        hgLeft (W.schemeTripleFirstOriginalMap_ground D a b c) rfl
  · apply literalDoublePullback_fst_eq (M b).model.hom
      (W.schemePatchBaseMap D b) (W.schemePairRightBase D a b)
      (ActualTripleSource.stageSecond R i P s D.stage a b c)
    · have hcomp := originalRestriction_comp A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b) (uP b)
        (ActualTripleSource.fullPair12 R i P s a b c)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
        (ActualTripleSource.fullSecond R i P s a b c)
        (ActualTripleSource.uTriple_pair12 R i P s uPair a b c)
        (hright a b)
        (ActualTripleSource.uTriple_second R i P s uP uPair hright a b c) rfl
      simpa only [Category.assoc, r,
        W.schemePatchPairRightOriginalMap_original,
        W.schemeTripleSecondOriginalMap_original] using
        congrArg (fun f => f ≫ (M b).originalMap) hcomp
    · exact CategoryTheory.groundRouteReadback
        (r ≫ W.schemePatchPairRightOriginalMap D a b)
        (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
          (W.schemePairRightBase D a b))
        (W.schemeTripleSecondOriginalMap D a b c)
        (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
          (ActualTripleSource.stageSecond R i P s D.stage a b c))
        ((A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫
          ActualTripleSource.fullProjection R i P s D.stage a b c)
        (ActualTripleSource.stagePair12 R i P s D.stage a b c)
        (W.schemePairRightBase D a b)
        (ActualTripleSource.stageSecond R i P s D.stage a b c)
        hgRight (W.schemeTripleSecondOriginalMap_ground D a b c) rfl
  · exact (W.schemeTripleFirstOriginalMap_ground D a b c).symm
  · exact (W.schemeTripleSecondOriginalMap_ground D a b c).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTriplePair12Iso_readback
