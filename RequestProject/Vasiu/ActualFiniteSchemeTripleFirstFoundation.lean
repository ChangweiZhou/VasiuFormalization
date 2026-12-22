import RequestProject.Vasiu.ActualFiniteSchemeTripleScalarTriangles
import RequestProject.Vasiu.ActualFiniteTripleSourceLegs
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


theorem schemeTripleFirst_square (a b c : P) :
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP a) (ActualTripleSource.fullFirst R i P s a b c) (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) ≫ (M a).originalMap) ≫ (M a).model.hom = (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ (((ActualTripleSource.fullProjection R i P s D.stage a b c) ≫ (ActualTripleSource.stageFirst R i P s D.stage a b c)) ≫ (W.schemePatchBaseMap D a)) := by
  have hres : SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP a) (ActualTripleSource.fullFirst R i P s a b c) (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) ≫ (A.baseChange (uP a)).hom = (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ (ActualTripleSource.fullFirst R i P s a b c) := by
    simpa only [AbelianSchemeCore.baseChange_hom, CommGroupSchemeOver.baseChange_hom]
      using (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP a) (ActualTripleSource.fullFirst R i P s a b c) (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c)).over
  calc
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP a) (ActualTripleSource.fullFirst R i P s a b c) (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) ≫ (M a).originalMap) ≫ (M a).model.hom = (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ ((ActualTripleSource.fullFirst R i P s a b c) ≫ actualLocalizedFullToRefined R i (s a) (M a).atlas.model.modelStage (M a).atlas.model.refinement (M a).refinement) := by
      rw [Category.assoc, (M a).originalMap_over, ← Category.assoc, hres, Category.assoc]
    _ = _ := congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
      (by simpa only [Category.assoc] using! (W.schemeTripleFirst_full_patch_square D a b c).symm)

def schemeTripleFirstOriginalMap (a b c : P) :=
  LiteralSchemeLift.doubleLift (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP a) (ActualTripleSource.fullFirst R i P s a b c) (ActualTripleSource.uTriple_first R i P s uP uPair hleft a b c) ≫ (M a).originalMap)
    (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom (M a).model.hom (ActualTripleSource.fullProjection R i P s D.stage a b c) (ActualTripleSource.stageFirst R i P s D.stage a b c) (W.schemePatchBaseMap D a)
    (W.schemeTripleFirst_square D a b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
