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


theorem schemeTripleThird_square (a b c : P) :
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP c) (ActualTripleSource.fullThird R i P s a b c) (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c) ≫ (M c).originalMap) ≫ (M c).model.hom = (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ (((ActualTripleSource.fullProjection R i P s D.stage a b c) ≫ (ActualTripleSource.stageThird R i P s D.stage a b c)) ≫ (W.schemePatchBaseMap D c)) := by
  have hres : SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP c) (ActualTripleSource.fullThird R i P s a b c) (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c) ≫ (A.baseChange (uP c)).hom = (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ (ActualTripleSource.fullThird R i P s a b c) := by
    simpa only [AbelianSchemeCore.baseChange_hom, CommGroupSchemeOver.baseChange_hom]
      using (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP c) (ActualTripleSource.fullThird R i P s a b c) (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c)).over
  calc
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP c) (ActualTripleSource.fullThird R i P s a b c) (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c) ≫ (M c).originalMap) ≫ (M c).model.hom = (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ ((ActualTripleSource.fullThird R i P s a b c) ≫ actualLocalizedFullToRefined R i (s c) (M c).atlas.model.modelStage (M c).atlas.model.refinement (M c).refinement) := by
      rw [Category.assoc, (M c).originalMap_over, ← Category.assoc, hres, Category.assoc]
    _ = _ := congrArg (fun f => (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom ≫ f)
      (by simpa only [Category.assoc] using! (W.schemeTripleThird_full_patch_square D a b c).symm)

def schemeTripleThirdOriginalMap (a b c : P) :=
  LiteralSchemeLift.doubleLift (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (ActualTripleSource.uTriple R i P s uPair a b c) (uP c) (ActualTripleSource.fullThird R i P s a b c) (ActualTripleSource.uTriple_third R i P s uP uPair hleft hright a b c) ≫ (M c).originalMap)
    (A.baseChange (ActualTripleSource.uTriple R i P s uPair a b c)).hom (M c).model.hom (ActualTripleSource.fullProjection R i P s D.stage a b c) (ActualTripleSource.stageThird R i P s D.stage a b c) (W.schemePatchBaseMap D c)
    (W.schemeTripleThird_square D a b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
