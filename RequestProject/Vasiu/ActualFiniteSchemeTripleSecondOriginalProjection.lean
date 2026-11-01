import RequestProject.Vasiu.ActualFiniteSchemeTripleSecondFoundation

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


theorem schemeTripleSecondOriginalMap_original (a b c : P) :
    W.schemeTripleSecondOriginalMap D a b c ≫
      pullback.fst (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b)) (ActualTripleSource.stageSecond R i P s D.stage a b c) ≫ pullback.fst (M b).model.hom (W.schemePatchBaseMap D b) = (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP b) (ActualTripleSource.fullSecond R i P s a b c) (ActualTripleSource.uTriple_second R i P s uP uPair hright a b c) ≫ (M b).originalMap) :=
  LiteralSchemeLift.doubleLift_fst_fst (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP b) (ActualTripleSource.fullSecond R i P s a b c) (ActualTripleSource.uTriple_second R i P s uP uPair hright a b c) ≫ (M b).originalMap)
    (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom (M b).model.hom (ActualTripleSource.fullProjection R i P s D.stage a b c) (ActualTripleSource.stageSecond R i P s D.stage a b c) (W.schemePatchBaseMap D b)
    (W.schemeTripleSecond_square D a b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
