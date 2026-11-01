import RequestProject.Vasiu.ActualFiniteSchemePairPatchReadback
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


theorem schemeCanonicalPairIso_patch_inv_readback (a b : P) :
    W.schemePatchPairRightOriginalMap D a b ≫ (W.schemeCanonicalPairIso D a b).inv =
      W.schemePatchPairLeftOriginalMap D a b := by
  exact CategoryTheory.iso_inv_readback_of_hom (W.schemeCanonicalPairIso D a b)
    (W.schemePatchPairLeftOriginalMap D a b) (W.schemePatchPairRightOriginalMap D a b)
    (W.schemeCanonicalPairIso_patch_readback D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
