import RequestProject.Vasiu.ActualFiniteSchemePairFourTwoComparisons
import RequestProject.Vasiu.ActualFiniteSchemePairTransportPairIso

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


/-- An iso between the literal twofold pullbacks of PATCH-indexed carriers.
No refined abelian/group record is constructed or retyped. -/
def schemeCanonicalPairIso (a b : P) :=
  (W.schemePairLeftFourTwoIso D a b).symm ≪≫
    W.schemeTransportedPairIso D a b ≪≫ W.schemePairRightFourTwoIso D a b

/-- Exact original-A readbacks on those same literal canonical carriers. Their
identification with canonical patch-only original maps is a separate projection check. -/
def schemeCanonicalLeftOriginalMap (a b : P) :=
  W.schemeTransportedLeftOriginalMap D a b ≫ (W.schemePairLeftFourTwoIso D a b).hom

def schemeCanonicalRightOriginalMap (a b : P) :=
  W.schemeTransportedRightOriginalMap D a b ≫ (W.schemePairRightFourTwoIso D a b).hom


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
