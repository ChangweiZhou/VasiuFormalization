import RequestProject.Vasiu.GlueTriplePullbackTransport
import RequestProject.Vasiu.ActualFiniteSchemeTripleModelIntersection
import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleData

/-! Exact native triple-pullback interface, without construction of GlueData. -/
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





def schemeNativePatch (a : P) : Scheme :=
  pullback (M a).model.hom (W.schemePatchBaseMap D a)

def schemeNativeOverlap (a b : P) : Scheme :=
  pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a b)

def schemeNativeOverlapInclusion (a b : P) :
    W.schemeNativeOverlap D a b ⟶ W.schemeNativePatch D a :=
  pullback.fst (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a b)

def schemeNativeTripleModel (a b c : P) : Scheme :=
  pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (ActualTripleSource.stageFirst R i P s D.stage a b c)

/-- Native t' has the literal pullback domain required by CategoryTheory.GlueData. -/
def schemeNativeTripleMap (a b c : P) :
    pullback (W.schemeNativeOverlapInclusion D a b) (W.schemeNativeOverlapInclusion D a c) ⟶
    pullback (W.schemeNativeOverlapInclusion D b c) (W.schemeNativeOverlapInclusion D b a) :=
  glueTriplePullbackMap
    (W.schemeNativePatch D) (W.schemeNativeOverlap D)
    (W.schemeNativeOverlapInclusion D) (W.schemeNativeTripleModel D)
    (W.schemeTripleFirstToPair12 D) (W.schemeTripleFirstToPair13 D)
    (W.schemeTripleFirst_intersection_isPullback D) (W.schemeTripleCycleIso D) a b c

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeTripleMap
