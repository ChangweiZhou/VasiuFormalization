import RequestProject.Vasiu.ActualFiniteNativePatchOpenLift
import RequestProject.Vasiu.ActualControlledScalarPatchRange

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

theorem schemeNativePatchGround_controlled_range (a : C.Index) :
    Set.range (W.schemeNativePatchGround D a) ⊆ actualControlledStageOpen R i O D.stage := by
  rintro x ⟨y,rfl⟩
  apply C.scalarPatch_range_subset D.stage a
  refine ⟨(pullback.snd (M a).model.hom (W.schemePatchBaseMap D a)) y, ?_⟩
  rfl

def schemeControlledNativePatchMap (a : C.Index) : W.schemeNativePatch D a ⟶
    actualControlledStageOpen R i O D.stage :=
  W.schemeNativePatchOpenLift D (actualControlledStageOpen R i O D.stage)
    (W.schemeNativePatchGround_controlled_range C D) a

theorem schemeControlledNativePatchMap_fac (a : C.Index) :
    W.schemeControlledNativePatchMap C D a ≫ (actualControlledStageOpen R i O D.stage).ι =
      W.schemeNativePatchGround D a :=
  W.schemeNativePatchOpenLift_fac D _ _ a

theorem schemeControlledNativePatchMap_compat (a b : C.Index) :
    W.schemeNativeOverlapInclusion D a b ≫ W.schemeControlledNativePatchMap C D a =
      ((W.schemeNativePairIso D a b).hom ≫ W.schemeNativeOverlapInclusion D b a) ≫
        W.schemeControlledNativePatchMap C D b :=
  W.schemeNativePatchOpenLift_compat D _ _ a b

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatchGround_controlled_range
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeControlledNativePatchMap_fac
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeControlledNativePatchMap_compat
