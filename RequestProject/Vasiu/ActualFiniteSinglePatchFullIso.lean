import RequestProject.Vasiu.ActualFiniteSinglePatchFullSquare
import RequestProject.Reuse.LocalizedRefinedModelReadbacks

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





/-- Actual original-A comparison after base change of this one common-stage patch. -/
def schemePatchFullIso (a : P) :
    pullback (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
      (W.schemePatchFullMap D a) ≅ (A.baseChange (uP a)).carrier :=
  localizedRefinedModelFullIso (M a).model.hom (W.schemePatchBaseMap D a)
    (W.schemePatchFullMap D a)
    (actualLocalizedFullToRefined R i (s a) (M a).atlas.model.modelStage
      (M a).atlas.model.refinement (M a).refinement)
    (W.schemePatchFullMap_square D a) ≪≫ (M a).fullIso

def schemePatchOriginalMap (a : P) :
    (A.baseChange (uP a)).carrier ⟶ W.schemeNativePatch D a :=
  (W.schemePatchFullIso D a).inv ≫ pullback.fst _ _

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchFullIso
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchOriginalMap
