import RequestProject.Vasiu.ActualFiniteSchemePairPatchReadback
import RequestProject.Reuse.OpaqueReadbackTransport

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


theorem schemeCanonicalPairIso_ground (a b : P) :
    (W.schemeCanonicalPairIso D a b).hom ≫
      pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
        (W.schemePairRightBase D a b) =
      pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a b) := by
  letI := W.schemePatchPairLeftOriginalMap_epi D a b
  exact OpaqueReadbackTransport.ground_of_epi
    (W.schemePatchPairLeftOriginalMap D a b) (W.schemePatchPairRightOriginalMap D a b)
    (W.schemeCanonicalPairIso D a b).hom
    (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
      (W.schemePairLeftBase D a b))
    (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
      (W.schemePairRightBase D a b))
    (W.schemeCanonicalPairIso_patch_readback D a b)
    ((W.schemePatchPairRightOriginalMap_ground D a b).trans
      (W.schemePatchPairLeftOriginalMap_ground D a b).symm)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
