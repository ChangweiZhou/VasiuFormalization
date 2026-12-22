import RequestProject.Vasiu.ActualFiniteSchemePairLeftFoundation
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
def schemePatchPairLeftGroupReadback (a b : P) :
    Readback (A.baseChange (uPair a b)).toCommGroupSchemeOver
      ((((M a).model.toCommGroupSchemeOver).baseChange
        (W.schemePatchBaseMap D a)).baseChange (W.schemePairLeftBase D a b))
      (W.schemePairFullMap D a b) (W.schemePatchPairLeftOriginalMap D a b) := by
  let q := SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP a)
    (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
    (hleft a b) ≫ (M a).originalMap
  have hs : ((W.schemePairFullMap D a b ≫ W.schemePairLeftBase D a b) ≫
      W.schemePatchBaseMap D a) =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
        actualLocalizedFullToRefined R i (s a) (M a).atlas.model.modelStage
          (M a).atlas.model.refinement (M a).refinement := by
    simpa only [Category.assoc] using! W.schemePairLeft_full_patch_square D a b
  let r : Readback (A.baseChange (uPair a b)).toCommGroupSchemeOver
      (M a).model.toCommGroupSchemeOver
      ((W.schemePairFullMap D a b ≫ W.schemePairLeftBase D a b) ≫
        W.schemePatchBaseMap D a) q := by
    rw [hs]
    exact (SameOriginalPatch.restrictionReadback A.toCommGroupSchemeOver
      (uPair a b) (uP a)
      (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
      (hleft a b)).comp (M a).originalReadback
  exact Readback.literalDoubleLiftReadback
    (A.baseChange (uPair a b)).toCommGroupSchemeOver (M a).model.toCommGroupSchemeOver
    (W.schemePairFullMap D a b) (W.schemePairLeftBase D a b)
    (W.schemePatchBaseMap D a) q r (W.schemePatchPairLeft_square D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchPairLeftGroupReadback
