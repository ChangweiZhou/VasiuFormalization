import RequestProject.Vasiu.ActualFiniteNativeTripleData
import RequestProject.Vasiu.ActualLocalizedFinalStageFlatten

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





def schemePatchFullMap (a : P) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s a) D.stage))

theorem schemePatchFullMap_square (a : P) :
    W.schemePatchFullMap D a ≫ W.schemePatchBaseMap D a =
      actualLocalizedFullToRefined R i (s a) (M a).atlas.model.modelStage
        (M a).atlas.model.refinement (M a).refinement := by
  change Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s a) D.stage)) ≫
    Spec.map (CommRingCat.ofHom (W.schemePatchRingMap D a)) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (actualLocalizedRefinedToOriginalStage_full R i (s a)
      (M a).atlas.model.modelStage (M a).atlas.model.refinement (M a).refinement
      (D.patchToCommon a))

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchFullMap_square
