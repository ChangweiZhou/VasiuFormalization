import RequestProject.Vasiu.ActualFiniteSchemePairScalars
import RequestProject.Reuse.LiteralSchemeTargetLift
import RequestProject.Vasiu.ActualLocalizedModelOriginalReadback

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


/-- The canonical source map uses only the original patch and actual scalar legs. -/
theorem schemePatchPairRight_square (a b : P) :
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) (hright a b) ≫ (M b).originalMap) ≫ (M b).model.hom =
      (A.baseChange (uPair a b)).hom ≫ (((W.schemePairFullMap D a b) ≫ (W.schemePairRightBase D a b)) ≫ (W.schemePatchBaseMap D b)) := by
  have hres : SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) (hright a b) ≫ (A.baseChange (uP b)).hom =
      (A.baseChange (uPair a b)).hom ≫ (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) := by
    simpa only [AbelianSchemeCore.baseChange_hom, CommGroupSchemeOver.baseChange_hom]
      using (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver (uPair a b) (uP b) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) (hright a b)).over
  calc
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) (hright a b) ≫ (M b).originalMap) ≫ (M b).model.hom = (A.baseChange (uPair a b)).hom ≫ ((Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) ≫ actualLocalizedFullToRefined R i (s b) (M b).atlas.model.modelStage (M b).atlas.model.refinement (M b).refinement) := by
      rw [Category.assoc, (M b).originalMap_over, ← Category.assoc,
        hres, Category.assoc]
    _ = _ := congrArg (fun f => (A.baseChange (uPair a b)).hom ≫ f)
      (by simpa only [Category.assoc] using! (W.schemePairRight_full_patch_square D a b).symm)

def schemePatchPairRightOriginalMap (a b : P) :=
  LiteralSchemeLift.doubleLift (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b) (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b)))) (hright a b) ≫ (M b).originalMap)
    (A.baseChange (uPair a b)).hom (M b).model.hom (W.schemePairFullMap D a b) (W.schemePairRightBase D a b) (W.schemePatchBaseMap D b)
    (W.schemePatchPairRight_square D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
