import RequestProject.Vasiu.ActualFiniteSchemePairRightFoundation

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


theorem schemePatchPairRightOriginalMap_cartesian (a b : P) :
    IsPullback (W.schemePatchPairRightOriginalMap D a b) (A.baseChange (uPair a b)).hom
      (pullback.snd (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b)) (W.schemePairRightBase D a b)) (W.schemePairFullMap D a b) := by
  apply LiteralSchemeLift.doubleLift_cartesian
  have hs : ((W.schemePairFullMap D a b) ≫ (W.schemePairRightBase D a b)) ≫ (W.schemePatchBaseMap D b) = (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) ≫ actualLocalizedFullToRefined R i (s b) (M b).atlas.model.modelStage (M b).atlas.model.refinement (M b).refinement := by
    simpa only [Category.assoc] using! W.schemePairRight_full_patch_square D a b
  rw [hs]
  exact (SameOriginalPatch.restriction_isPullback A.toCommGroupSchemeOver
    (uPair a b) (uP b) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) (hright a b)).paste_horiz (M b).original_isPullback

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
