import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairIdentification
import RequestProject.Vasiu.ActualFiniteTripleScalarSource
import RequestProject.Reuse.LiteralNormalizedOverlap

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


/-- The original pair comparison restricted to the literal triple overlap,
then normalized to patch-only triple carriers by the existing associator. -/
def schemeTriplePair12Iso (a b c : P) :=
  LiteralNormalizedOverlap.iso
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (W.schemePairLeftBase D a b) (W.schemePairRightBase D a b)
    (ActualTripleSource.stagePair12 R i P s D.stage a b c)
    (ActualTripleSource.stageFirst R i P s D.stage a b c)
    (ActualTripleSource.stageSecond R i P s D.stage a b c)
    (rfl) (rfl)
    (W.schemeCanonicalPairIso D a b) (W.schemeCanonicalPairIso_ground D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
