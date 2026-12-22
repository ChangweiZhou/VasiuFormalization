import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleData
import RequestProject.Vasiu.ActualTripleCyclicOriginalPatchReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleSecondOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleSecondGroundProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstGroundProjection
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair12Readback
import RequestProject.Vasiu.ActualLocalizedCycleSpecNaturality
import RequestProject.Reuse.LiteralDoublePullbackReadback
import RequestProject.Reuse.CyclicProjectionReadback

/-! Exact same-original-A readbacks for the literal cyclic carrier map. -/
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



theorem schemeTripleCycleBaseIso_readback (a b c : P) :
    W.schemeTripleSecondOriginalMap D a b c ≫ (W.schemeTripleCycleBaseIso D a b c).hom =
    ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      W.schemeTripleFirstOriginalMap D b c a := by
  let r := ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright a b c
  let rho := (actualLocalizedStageCycleSpecIso R i (s a) (s b) (s c) D.stage).hom
  have hb : W.schemeTripleSecondOriginalMap D a b c ≫ pullback.snd _ _ ≫ rho =
      (r ≫ W.schemeTripleFirstOriginalMap D b c a) ≫ pullback.snd _ _ := by
    exact cyclic_ground_readback
      (W.schemeTripleSecondOriginalMap D a b c)
      (W.schemeTripleFirstOriginalMap D b c a) _ _ _ _ r _ _ _ rho
      (W.schemeTripleSecondOriginalMap_ground D a b c)
      (W.schemeTripleFirstOriginalMap_ground D b c a)
      (ActualTripleSource.cycleOriginalMap_ground R i P s A uP uPair hleft hright a b c)
      (actualLocalizedCycleSpec_full R i (s a) (s b) (s c) D.stage)
  have hx : W.schemeTripleSecondOriginalMap D a b c ≫ pullback.fst _ _ ≫
        pullback.fst (M b).model.hom (W.schemePatchBaseMap D b) =
      (r ≫ W.schemeTripleFirstOriginalMap D b c a) ≫ pullback.fst _ _ ≫
        pullback.fst (M b).model.hom (W.schemePatchBaseMap D b) := by
    exact cyclic_original_readback
      (W.schemeTripleSecondOriginalMap D a b c)
      (W.schemeTripleFirstOriginalMap D b c a) r _ _ _ _ _ (M b).originalMap
      (W.schemeTripleSecondOriginalMap_original D a b c)
      (W.schemeTripleFirstOriginalMap_original D b c a)
      (ActualTripleSource.cycleOriginalMap_patchFirst R i P s A uP uPair hleft hright a b c)
  have hi : W.schemeTripleSecondOriginalMap D a b c ≫ pullback.fst _ _ =
      (r ≫ W.schemeTripleFirstOriginalMap D b c a) ≫ pullback.fst _ _ := by
    apply literalDoublePullback_fst_eq (M b).model.hom (W.schemePatchBaseMap D b)
      (ActualTripleSource.stageSecond R i P s D.stage a b c)
      (ActualTripleSource.stageFirst R i P s D.stage b c a)
      (W.schemeTripleSecondOriginalMap D a b c)
      (r ≫ W.schemeTripleFirstOriginalMap D b c a) hx
    simpa only [rho, Category.assoc, W.schemeTripleCycle_base_first D a b c] using!
      congrArg (fun f => f ≫ ActualTripleSource.stageFirst R i P s D.stage b c a) hb
  exact literalBaseIsoRestriction_readback _ _ _ _ _ _ _ hi hb


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycleBaseIso_readback
