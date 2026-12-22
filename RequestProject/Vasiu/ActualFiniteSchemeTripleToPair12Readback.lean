import RequestProject.Vasiu.ActualFiniteSchemeTripleModelIntersection
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstGroundProjection
import RequestProject.Vasiu.ActualFiniteSchemePairLeftOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemePairLeftGroundProjection
import RequestProject.Reuse.CyclicProjectionReadback
import RequestProject.Reuse.LiteralDoublePullbackReadback
import RequestProject.Reuse.LiteralRestrictionReadback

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




theorem schemeTripleFirstToPair12_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫ W.schemeTripleFirstToPair12 D a b c =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b)
        (ActualTripleSource.fullPair12 R i P s a b c) (ActualTripleSource.uTriple_pair12 R i P s uPair a b c) ≫
          W.schemePatchPairLeftOriginalMap D a b := by
  let r := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b)
    (ActualTripleSource.fullPair12 R i P s a b c) (ActualTripleSource.uTriple_pair12 R i P s uPair a b c)
  have hb : W.schemeTripleFirstOriginalMap D a b c ≫ pullback.snd _ _ ≫
      ActualTripleSource.stagePair12 R i P s D.stage a b c =
      (r ≫ W.schemePatchPairLeftOriginalMap D a b) ≫ pullback.snd _ _ := by
    exact cyclic_ground_readback
      (W.schemeTripleFirstOriginalMap D a b c) (W.schemePatchPairLeftOriginalMap D a b)
      _ _ _ _ r _ _ _ _
      (W.schemeTripleFirstOriginalMap_ground D a b c)
      (W.schemePatchPairLeftOriginalMap_ground D a b)
      (originalRestriction_snd A.toCommGroupSchemeOver _ _ _ _)
      (ActualTripleSource.pair12_full_square R i P s D.stage a b c)
  have hc := originalRestriction_comp A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b) (uP a)
    (ActualTripleSource.fullPair12 R i P s a b c)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
    (ActualTripleSource.fullFirst R i P s a b c)
    (ActualTripleSource.uTriple_pair12 R i P s uPair a b c) (hleft a b)
    (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) rfl
  have hx : W.schemeTripleFirstOriginalMap D a b c ≫ pullback.fst _ _ ≫
      pullback.fst (M a).model.hom (W.schemePatchBaseMap D a) =
      (r ≫ W.schemePatchPairLeftOriginalMap D a b) ≫ pullback.fst _ _ ≫
      pullback.fst (M a).model.hom (W.schemePatchBaseMap D a) := by
    exact cyclic_original_readback
      (W.schemeTripleFirstOriginalMap D a b c) (W.schemePatchPairLeftOriginalMap D a b)
      r _ _ _ _ _ (M a).originalMap
      (W.schemeTripleFirstOriginalMap_original D a b c)
      (W.schemePatchPairLeftOriginalMap_original D a b) hc
  have hi : W.schemeTripleFirstOriginalMap D a b c ≫ pullback.fst _ _ =
      (r ≫ W.schemePatchPairLeftOriginalMap D a b) ≫ pullback.fst _ _ := by
    apply literalDoublePullback_fst_eq (M a).model.hom (W.schemePatchBaseMap D a)
      (ActualTripleSource.stageFirst R i P s D.stage a b c) (W.schemePairLeftBase D a b)
      (W.schemeTripleFirstOriginalMap D a b c) (r ≫ W.schemePatchPairLeftOriginalMap D a b) hx
    have hs : ActualTripleSource.stagePair12 R i P s D.stage a b c ≫
        W.schemePairLeftBase D a b = ActualTripleSource.stageFirst R i P s D.stage a b c := rfl
    simpa only [Category.assoc, hs] using!
      congrArg (fun f => f ≫ W.schemePairLeftBase D a b) hb
  exact literalRestriction_readback _ _ _ _ rfl _ _ hi hb

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleFirstToPair12_readback
