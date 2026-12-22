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
def schemeTriplePair23Iso (a b c : P) :=
  LiteralNormalizedOverlap.iso
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (pullback.snd (M c).model.hom (W.schemePatchBaseMap D c))
    (W.schemePairLeftBase D b c) (W.schemePairRightBase D b c)
    (ActualTripleSource.stagePair23 R i P s D.stage a b c)
    (ActualTripleSource.stageSecond R i P s D.stage a b c)
    (ActualTripleSource.stageThird R i P s D.stage a b c)
    (by
      simpa only [schemePairLeftBase, ActualTripleSource.stageSecond] using!
        (ActualTripleSource.stage_second_routes R i P s D.stage a b c).symm) (by
      simpa only [schemePairRightBase, ActualTripleSource.stageThird] using!
        (ActualTripleSource.stage_third_routes R i P s D.stage a b c).symm)
    (W.schemeCanonicalPairIso D b c) (W.schemeCanonicalPairIso_ground D b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
