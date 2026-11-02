import RequestProject.Reuse.GenericPullbackGroundComposition
import RequestProject.Vasiu.ActualFiniteSinglePatchFullIso
import RequestProject.Reuse.LocalizedCommonPatchOriginalReadback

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





theorem schemePatchFullIso_over (a : P) :
    (W.schemePatchFullIso D a).inv ≫ pullback.snd _ _ = (A.baseChange (uP a)).hom :=
  localizedRefinedModelFullIso_trans_over (M a).model.hom (W.schemePatchBaseMap D a)
    (W.schemePatchFullMap D a) _ (W.schemePatchFullMap_square D a)
    (M a).fullIso _ (M a).fullIso_over

theorem schemePatchOriginalMap_original (a : P) :
    W.schemePatchOriginalMap D a ≫
      pullback.fst (M a).model.hom (W.schemePatchBaseMap D a) = (M a).originalMap :=
  localizedCommonPatch_original_readback (M a).model.hom (W.schemePatchBaseMap D a)
    (W.schemePatchFullMap D a) _ (W.schemePatchFullMap_square D a)
    (M a).fullIso (M a).originalMap (M a).originalMap_eq.symm

theorem schemePatchOriginalMap_ground (a : P) :
    W.schemePatchOriginalMap D a ≫
      pullback.snd (M a).model.hom (W.schemePatchBaseMap D a) =
      (A.baseChange (uP a)).hom ≫ W.schemePatchFullMap D a :=
  genericPullbackGroundComposition
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePatchFullMap D a) (W.schemePatchFullIso D a)
    (A.baseChange (uP a)).hom (W.schemePatchFullIso_over D a)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchFullIso_over
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchOriginalMap_original
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePatchOriginalMap_ground
