import RequestProject.Vasiu.ActualFiniteSchemePairTransport
import RequestProject.Vasiu.ActualFiniteSchemeCanonicalPairReadbacks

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


theorem schemeCanonicalLeftOriginalMap_eq_patch (a b : P) :
    W.schemeCanonicalLeftOriginalMap D a b = W.schemePatchPairLeftOriginalMap D a b := by
  dsimp only [schemeCanonicalLeftOriginalMap, schemePairLeftFourTwoIso]
  apply fourTwoBaseChangeIso_readback
  · exact (W.schemeTransportedLeftOriginalMap_original D a b).trans
      (W.schemePatchPairLeftOriginalMap_original D a b).symm
  · exact (W.schemeTransportedLeftOriginalMap_ground D a b).trans
      (W.schemePatchPairLeftOriginalMap_ground D a b).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
