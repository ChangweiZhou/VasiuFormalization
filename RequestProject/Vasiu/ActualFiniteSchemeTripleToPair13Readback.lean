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




theorem schemeTripleFirstToPair13_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫ W.schemeTripleFirstToPair13 D a b c =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c)
        (ActualTripleSource.fullPair13 R i P s a b c) (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c) ≫
          W.schemePatchPairLeftOriginalMap D a c := by
  let r := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c)
    (ActualTripleSource.fullPair13 R i P s a b c) (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c)
  have hb : W.schemeTripleFirstOriginalMap D a b c ≫ pullback.snd _ _ ≫
      ActualTripleSource.stagePair13 R i P s D.stage a b c =
      (r ≫ W.schemePatchPairLeftOriginalMap D a c) ≫ pullback.snd _ _ := by
    exact cyclic_ground_readback
      (W.schemeTripleFirstOriginalMap D a b c) (W.schemePatchPairLeftOriginalMap D a c)
      _ _ _ _ r _ _ _ _
      (W.schemeTripleFirstOriginalMap_ground D a b c)
      (W.schemePatchPairLeftOriginalMap_ground D a c)
      (originalRestriction_snd A.toCommGroupSchemeOver _ _ _ _)
      (ActualTripleSource.pair13_full_square R i P s D.stage a b c)
  have hc := originalRestriction_comp A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a c) (uP a)
    (ActualTripleSource.fullPair13 R i P s a b c)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s c))))
    (ActualTripleSource.fullFirst R i P s a b c)
    (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft a b c) (hleft a c)
    (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) (ActualTripleSource.full_first_routes R i P s a b c).symm
  have hx : W.schemeTripleFirstOriginalMap D a b c ≫ pullback.fst _ _ ≫
      pullback.fst (M a).model.hom (W.schemePatchBaseMap D a) =
      (r ≫ W.schemePatchPairLeftOriginalMap D a c) ≫ pullback.fst _ _ ≫
      pullback.fst (M a).model.hom (W.schemePatchBaseMap D a) := by
    exact cyclic_original_readback
      (W.schemeTripleFirstOriginalMap D a b c) (W.schemePatchPairLeftOriginalMap D a c)
      r _ _ _ _ _ (M a).originalMap
      (W.schemeTripleFirstOriginalMap_original D a b c)
      (W.schemePatchPairLeftOriginalMap_original D a c) hc
  have hi : W.schemeTripleFirstOriginalMap D a b c ≫ pullback.fst _ _ =
      (r ≫ W.schemePatchPairLeftOriginalMap D a c) ≫ pullback.fst _ _ := by
    apply literalDoublePullback_fst_eq (M a).model.hom (W.schemePatchBaseMap D a)
      (ActualTripleSource.stageFirst R i P s D.stage a b c) (W.schemePairLeftBase D a c)
      (W.schemeTripleFirstOriginalMap D a b c) (r ≫ W.schemePatchPairLeftOriginalMap D a c) hx
    have hs : ActualTripleSource.stagePair13 R i P s D.stage a b c ≫
        W.schemePairLeftBase D a c = ActualTripleSource.stageFirst R i P s D.stage a b c := (ActualTripleSource.stage_first_routes R i P s D.stage a b c).symm
    simpa only [Category.assoc, hs] using!
      congrArg (fun f => f ≫ W.schemePairLeftBase D a c) hb
  exact literalRestriction_readback _ _ _ _ (ActualTripleSource.stage_first_routes R i P s D.stage a b c).symm _ _ hi hb

run_cmd do
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "PAIR13_ELAB_DONE"
    err.flush
  let env ← Lean.getEnv
  let checked := env.checked.get
  match checked.find? `VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleFirstToPair13_readback with
  | some (.defnInfo _) | some (.thmInfo _) => pure ()
  | _ => throwError "Completed checked declaration missing: pair13"
  Lean.Elab.Command.liftIO do
    let err ← IO.getStderr
    err.putStrLn "PAIR13_KERNEL_DONE"
    err.flush


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
