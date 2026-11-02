import RequestProject.Vasiu.ControlledPairStageCartesian
import RequestProject.Vasiu.ActualFiniteSchemePairLeftCartesian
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

theorem schemeControlledPairOriginal_isPullback (a b : C.Index) :
    IsPullback (W.schemePatchPairLeftOriginalMap D a b)
      ((A.baseChange (uPair a b)).hom ≫
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫
          C.controlledFullPatchMap a))
      (pullback.snd (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
        (W.schemePairLeftBase D a b) ≫
          (W.schemePairLeftBase D a b ≫ C.controlledStagePatchMap D.stage a))
      (originalControlledFullStageMap R i O D.stage) :=
  (W.schemePatchPairLeftOriginalMap_cartesian D a b).paste_vert
    (C.controlledPairStage_isPullback D.stage a b).flip

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeControlledPairOriginal_isPullback
