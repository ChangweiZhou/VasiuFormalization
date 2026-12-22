import RequestProject.Vasiu.ActualFiniteSchemePairRightFoundation
import RequestProject.Reuse.LiteralDoubleLiftGroupReadback
import RequestProject.Reuse.GroupReadbackChain

/-! Group readback for the exact canonical literal q2 map. Only the original
model's commutative-group package and its two genuine base changes occur. -/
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

/-- The literal q2 has all original group-operation readbacks. -/
def schemePatchPairRightGroupReadback (a b : P) :
    Readback (A.baseChange (uPair a b)).toCommGroupSchemeOver
      ((((M b).model.toCommGroupSchemeOver).baseChange
        (W.schemePatchBaseMap D b)).baseChange (W.schemePairRightBase D a b))
      (W.schemePairFullMap D a b) (W.schemePatchPairRightOriginalMap D a b) := by
  let q := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
    (hright a b) ≫ (M b).originalMap
  have hs : ((W.schemePairFullMap D a b ≫ W.schemePairRightBase D a b) ≫
      W.schemePatchBaseMap D b) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
        actualLocalizedFullToRefined R i (s b) (M b).atlas.model.modelStage
          (M b).atlas.model.refinement (M b).refinement := by
    simpa only [Category.assoc] using! W.schemePairRight_full_patch_square D a b
  let r : Readback (A.baseChange (uPair a b)).toCommGroupSchemeOver
      (M b).model.toCommGroupSchemeOver
      ((W.schemePairFullMap D a b ≫ W.schemePairRightBase D a b) ≫
        W.schemePatchBaseMap D b) q := by
    rw [hs]
    exact (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
      (uPair a b) (uP b)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
      (hright a b)).comp (M b).originalReadback
  exact Readback.literalDoubleLiftReadback
    (A.baseChange (uPair a b)).toCommGroupSchemeOver (M b).model.toCommGroupSchemeOver
    (W.schemePairFullMap D a b) (W.schemePairRightBase D a b)
    (W.schemePatchBaseMap D b) q r (W.schemePatchPairRight_square D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchPairRightGroupReadback
