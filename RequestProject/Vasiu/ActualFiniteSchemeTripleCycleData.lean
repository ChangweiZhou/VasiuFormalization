import RequestProject.Reuse.LiteralBaseIsoRestriction
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair12
import RequestProject.Vasiu.ActualLocalizedCycleSpecPatchLegs

/-! The actual cyclic triple carrier iso: pair12 comparison, followed by
restriction along the genuine abc-to-bca scalar isomorphism. -/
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



theorem schemeTripleCycle_base_first (a b c : P) :
    (actualLocalizedStageCycleSpecIso R i (s a) (s b) (s c) D.stage).hom ≫
      ActualTripleSource.stageFirst R i P s D.stage b c a =
    ActualTripleSource.stageSecond R i P s D.stage a b c :=
  actualLocalizedStageCycleSpec_first R i (s a) (s b) (s c) D.stage

def schemeTripleCycleBaseIso (a b c : P) :=
  literalBaseIsoRestriction
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (ActualTripleSource.stageSecond R i P s D.stage a b c)
    (ActualTripleSource.stageFirst R i P s D.stage b c a)
    (actualLocalizedStageCycleSpecIso R i (s a) (s b) (s c) D.stage)
    (W.schemeTripleCycle_base_first D a b c)

/-- T_aabc is mapped to T_bbca; e_ab alone is not mistaken for this map. -/
def schemeTripleCycleIso (a b c : P) :=
  W.schemeTriplePair12Iso D a b c ≪≫ W.schemeTripleCycleBaseIso D a b c

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycleBaseIso
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycleIso
