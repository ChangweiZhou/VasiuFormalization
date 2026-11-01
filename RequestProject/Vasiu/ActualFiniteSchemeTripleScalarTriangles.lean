import RequestProject.Vasiu.ActualFiniteTripleScalarSource
import RequestProject.Vasiu.ActualFiniteSchemePairScalars

/- Triple full-to-original-model scalar triangles on the
ONE common original stage. This file constructs no q map or scheme isomorphism. -/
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



theorem schemeTripleFirst_full_patch_square (a b c : P) :
    ActualTripleSource.fullProjection R i P s D.stage a b c ≫
      ActualTripleSource.stageFirst R i P s D.stage a b c ≫ W.schemePatchBaseMap D a =
    ActualTripleSource.fullFirst R i P s a b c ≫
      actualLocalizedFullToRefined R i (s a) (M a).atlas.model.modelStage
        (M a).atlas.model.refinement (M a).refinement := by
  change ActualTripleSource.fullProjection R i P s D.stage a b c ≫
    (ActualTripleSource.stagePair12 R i P s D.stage a b c ≫ W.schemePairLeftBase D a b) ≫
      W.schemePatchBaseMap D a = _
  calc
    _ = (ActualTripleSource.fullProjection R i P s D.stage a b c ≫
      ActualTripleSource.stagePair12 R i P s D.stage a b c) ≫
      (W.schemePairLeftBase D a b ≫ W.schemePatchBaseMap D a) := by
        simp only [Category.assoc]
    _ = (ActualTripleSource.fullPair12 R i P s a b c ≫ W.schemePairFullMap D a b) ≫
      (W.schemePairLeftBase D a b ≫ W.schemePatchBaseMap D a) := by
        dsimp only [ActualTripleSource.fullProjection, schemePairFullMap]
        rw [ActualTripleSource.pair12_full_square]
    _ = _ := by
      rw [Category.assoc, W.schemePairLeft_full_patch_square D a b]
      simp only [ActualTripleSource.fullFirst, ActualTripleSource.fullSecond,
        ActualTripleSource.fullThird, Category.assoc]

theorem schemeTripleSecond_full_patch_square (a b c : P) :
    ActualTripleSource.fullProjection R i P s D.stage a b c ≫
      ActualTripleSource.stageSecond R i P s D.stage a b c ≫ W.schemePatchBaseMap D b =
    ActualTripleSource.fullSecond R i P s a b c ≫
      actualLocalizedFullToRefined R i (s b) (M b).atlas.model.modelStage
        (M b).atlas.model.refinement (M b).refinement := by
  change ActualTripleSource.fullProjection R i P s D.stage a b c ≫
    (ActualTripleSource.stagePair12 R i P s D.stage a b c ≫ W.schemePairRightBase D a b) ≫
      W.schemePatchBaseMap D b = _
  calc
    _ = (ActualTripleSource.fullProjection R i P s D.stage a b c ≫
      ActualTripleSource.stagePair12 R i P s D.stage a b c) ≫
      (W.schemePairRightBase D a b ≫ W.schemePatchBaseMap D b) := by
        simp only [Category.assoc]
    _ = (ActualTripleSource.fullPair12 R i P s a b c ≫ W.schemePairFullMap D a b) ≫
      (W.schemePairRightBase D a b ≫ W.schemePatchBaseMap D b) := by
        dsimp only [ActualTripleSource.fullProjection, schemePairFullMap]
        rw [ActualTripleSource.pair12_full_square]
    _ = _ := by
      rw [Category.assoc, W.schemePairRight_full_patch_square D a b]
      simp only [ActualTripleSource.fullFirst, ActualTripleSource.fullSecond,
        ActualTripleSource.fullThird, Category.assoc]

theorem schemeTripleThird_full_patch_square (a b c : P) :
    ActualTripleSource.fullProjection R i P s D.stage a b c ≫
      ActualTripleSource.stageThird R i P s D.stage a b c ≫ W.schemePatchBaseMap D c =
    ActualTripleSource.fullThird R i P s a b c ≫
      actualLocalizedFullToRefined R i (s c) (M c).atlas.model.modelStage
        (M c).atlas.model.refinement (M c).refinement := by
  change ActualTripleSource.fullProjection R i P s D.stage a b c ≫
    (ActualTripleSource.stagePair13 R i P s D.stage a b c ≫ W.schemePairRightBase D a c) ≫
      W.schemePatchBaseMap D c = _
  calc
    _ = (ActualTripleSource.fullProjection R i P s D.stage a b c ≫
      ActualTripleSource.stagePair13 R i P s D.stage a b c) ≫
      (W.schemePairRightBase D a c ≫ W.schemePatchBaseMap D c) := by
        simp only [Category.assoc]
    _ = (ActualTripleSource.fullPair13 R i P s a b c ≫ W.schemePairFullMap D a c) ≫
      (W.schemePairRightBase D a c ≫ W.schemePatchBaseMap D c) := by
        dsimp only [ActualTripleSource.fullProjection, schemePairFullMap]
        rw [ActualTripleSource.pair13_full_square]
    _ = _ := by
      rw [Category.assoc, W.schemePairRight_full_patch_square D a c]
      simp only [ActualTripleSource.fullFirst, ActualTripleSource.fullSecond,
        ActualTripleSource.fullThird, Category.assoc]

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleFirst_full_patch_square
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleSecond_full_patch_square
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleThird_full_patch_square
