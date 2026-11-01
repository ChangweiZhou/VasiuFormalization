import RequestProject.Reuse.LiteralModelIntersectionPullback
import RequestProject.Vasiu.ActualFiniteSchemePairScalars
import RequestProject.Vasiu.ActualFiniteTripleScalarSource
import RequestProject.Vasiu.ActualLocalizedTriplePullback

/-! The actual triple intersection of the two left-pair overlaps over patch a.
Only literal scheme carriers and the produced scalar cartesian square occur. -/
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



/-- The triple-first carrier is the existing literal double pullback. -/
def schemeTripleFirstToPair12 (a b c : P) :
    pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
      (ActualTripleSource.stageFirst R i P s D.stage a b c) ⟶
    pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
      (W.schemePairLeftBase D a b) :=
  literalModelIntersectionLeft
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (ActualTripleSource.stagePair12 R i P s D.stage a b c)
    (W.schemePairLeftBase D a b)

def schemeTripleFirstToPair13 (a b c : P) :
    pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
      (ActualTripleSource.stageFirst R i P s D.stage a b c) ⟶
    pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
      (W.schemePairLeftBase D a c) :=
  literalModelIntersectionRight
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (ActualTripleSource.stagePair12 R i P s D.stage a b c)
    (ActualTripleSource.stagePair13 R i P s D.stage a b c)
    (W.schemePairLeftBase D a b) (W.schemePairLeftBase D a c)
    (actualLocalizedStageTriple_isPullback R i (s a) (s b) (s c) D.stage)

/-- Exact H_abc on the actual models, suitable for a later gluing construction.
No transition or native GlueData is constructed by this theorem. -/
theorem schemeTripleFirst_intersection_isPullback (a b c : P) :
    IsPullback (W.schemeTripleFirstToPair12 D a b c)
      (W.schemeTripleFirstToPair13 D a b c)
      (pullback.fst (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a b))
      (pullback.fst (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a c)) :=
  literalModelIntersection_isPullback
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (ActualTripleSource.stagePair12 R i P s D.stage a b c)
    (ActualTripleSource.stagePair13 R i P s D.stage a b c)
    (W.schemePairLeftBase D a b) (W.schemePairLeftBase D a c)
    (actualLocalizedStageTriple_isPullback R i (s a) (s b) (s c) D.stage)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleFirst_intersection_isPullback
