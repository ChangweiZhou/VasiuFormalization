import RequestProject.Vasiu.ActualFiniteSchemePairScalars
import RequestProject.Reuse.FourTwoBaseChangeComparison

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


def schemePairLeftFourTwoIso (a b : P) :=
  fourTwoBaseChangeIso (M a).model.hom
    (Spec.map (CommRingCat.ofHom (W.pair a b).common.firstProductMap))
    (canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).common.stage)
    (W.pair a b).refinement.baseMap (W.schemePairToCommonBaseMap D a b)
    (W.schemePatchBaseMap D a) (W.schemePairLeftBase D a b)
    (W.schemePairLeftFourTwo_scalar D a b)

def schemePairRightFourTwoIso (a b : P) :=
  fourTwoBaseChangeIso (M b).model.hom
    (Spec.map (CommRingCat.ofHom (W.pair a b).common.secondProductMap))
    (canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).common.stage)
    (W.pair a b).refinement.baseMap (W.schemePairToCommonBaseMap D a b)
    (W.schemePatchBaseMap D b) (W.schemePairRightBase D a b)
    (W.schemePairRightFourTwo_scalar D a b)


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
