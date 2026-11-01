import RequestProject.Vasiu.ActualFiniteSchemePairLeftFoundation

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


theorem schemePatchPairLeftOriginalMap_original (a b : P) :
    W.schemePatchPairLeftOriginalMap D a b ≫
      pullback.fst (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a)) (W.schemePairLeftBase D a b) ≫
      pullback.fst (M a).model.hom (W.schemePatchBaseMap D a) = (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP a) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b)))) (hleft a b) ≫ (M a).originalMap) :=
  LiteralSchemeLift.doubleLift_fst_fst (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP a) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b)))) (hleft a b) ≫ (M a).originalMap)
    (A.baseChange (uPair a b)).hom (M a).model.hom (W.schemePairFullMap D a b) (W.schemePairLeftBase D a b) (W.schemePatchBaseMap D a)
    (W.schemePatchPairLeft_square D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
