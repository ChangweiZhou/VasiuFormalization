import RequestProject.Vasiu.ActualControlledNativePatchLift
import RequestProject.Vasiu.OriginalControlledStagePatchLifts

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
  (C : OriginalSaturatedPrincipalCover R i O)
  {U : Scheme} {A : AbelianSchemeCore U}
  {uP : ∀ a : C.Index, Spec (.of (actualLocalizedFullRing R i (C.element a))) ⟶ U}
  {uPair : ∀ a b : C.Index,
    Spec (.of (actualLocalizedFullRing R i (C.element a * C.element b))) ⟶ U}
  {hleft : ∀ a b, Spec.map (CommRingCat.ofHom
    (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫ uP a = uPair a b}
  {hright : ∀ a b, Spec.map (CommRingCat.ofHom
    (actualLocalizedFullProductRight R i (C.element a) (C.element b))) ≫ uP b = uPair a b}
  {M : ∀ a : C.Index, ActualLocalizedAbelianModel R i (C.element a) (A.baseChange (uP a))}
namespace ActualFinitePairWitnesses
variable (W : ActualFinitePairWitnesses R i C.Index C.element A uP uPair hleft hright M)
  (D : W.CommonStage)

theorem schemeControlledNativePatchMap_factor (a : C.Index) :
    W.schemeControlledNativePatchMap C D a =
      pullback.snd (M a).model.hom (W.schemePatchBaseMap D a) ≫
        C.controlledStagePatchMap D.stage a := by
  apply (cancel_mono (actualControlledStageOpen R i O D.stage).ι).mp
  rw [W.schemeControlledNativePatchMap_fac C D a, Category.assoc,
    C.controlledStagePatchMap_fac D.stage a]
  rfl

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeControlledNativePatchMap_factor
