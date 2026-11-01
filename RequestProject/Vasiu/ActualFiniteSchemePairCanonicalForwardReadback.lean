import RequestProject.Vasiu.ActualFiniteSchemePairCanonicalIsoMaps
import RequestProject.Reuse.IsoConjugationReadback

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


theorem schemeCanonicalPairIso_readback (a b : P) :
    W.schemeCanonicalLeftOriginalMap D a b ≫ (W.schemeCanonicalPairIso D a b).hom =
      W.schemeCanonicalRightOriginalMap D a b :=
  CategoryTheory.conjugatedIso_hom_readback
    (W.schemePairLeftFourTwoIso D a b) (W.schemeTransportedPairIso D a b)
    (W.schemePairRightFourTwoIso D a b)
    (W.schemeTransportedLeftOriginalMap D a b) (W.schemeTransportedRightOriginalMap D a b)
    (W.schemeTransportedPairIso_readback D a b)


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
