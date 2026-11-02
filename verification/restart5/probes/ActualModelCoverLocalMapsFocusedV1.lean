import RequestProject.Reuse.GenericLocalComparison
import RequestProject.Reuse.GenericNativeComponent
import RequestProject.Reuse.GenericSourceComponent
import RequestProject.Vasiu.ActualControlledPatchFactor
import RequestProject.Vasiu.OriginalControlledPatchCartesian
import RequestProject.Vasiu.OriginalControlledFullOpenCover
import RequestProject.Vasiu.OriginalControlledStageOpenCover
import RequestProject.Reuse.LocalizedCommonPatchOriginalReadback
import RequestProject.Vasiu.ActualFiniteSinglePatchFullSquare
import RequestProject.Vasiu.ActualFiniteSinglePatchFullIso
import RequestProject.Vasiu.ActualFiniteSinglePatchFullReadbacks
import RequestProject.Vasiu.OriginalSaturatedCanonicalPairCompatibility
import RequestProject.Vasiu.ActualLocalizedAbelianModel
import RequestProject.Vasiu.ActualFinitePairWitnessStage
import Mathlib.AlgebraicGeometry.Gluing
import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleReadback
import RequestProject.Vasiu.ActualFiniteSchemeNativePairReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleToPair12Readback
import RequestProject.Vasiu.ActualFiniteSchemeTripleToPair13Readback
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstEpi
import RequestProject.Vasiu.ActualLocalizedCycleSpecPairLegs
import RequestProject.Vasiu.ActualFiniteNativeTripleData
import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleThree
import RequestProject.Vasiu.ActualLocalizedNativeOverlapGeometry
import RequestProject.Vasiu.ActualFiniteSchemeNativePairData
import RequestProject.Vasiu.ActualFiniteSchemeDiagonalNormalization
import RequestProject.Vasiu.ActualLocalizedDiagonalSwap
import RequestProject.Reuse.LiteralDiagonalComparisonIdentity
import RequestProject.Vasiu.ActualControlledNativePatchLift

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




theorem schemeTripleCycle_native_leg (a b c : P) :
    (W.schemeTripleCycleIso D a b c).hom ≫ W.schemeTripleFirstToPair13 D b c a =
      W.schemeTripleFirstToPair12 D a b c ≫ (W.schemeNativePairIso D a b).hom := by
  letI : Epi (W.schemeTripleFirstOriginalMap D a b c) :=
    W.schemeTripleFirstOriginalMap_epi D a b c
  have hs := originalRestriction_square A.toCommGroupSchemeOver
    (ActualTripleSource.uTriple R i P s uPair a b c)
    (ActualTripleSource.uTriple R i P s uPair b c a)
    (uPair a b) (uPair b a)
    (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom
    (ActualTripleSource.fullPair13 R i P s b c a)
    (ActualTripleSource.fullPair12 R i P s a b c)
    (W.schemeSwapFullMap a b)
    (ActualTripleSource.uTriple_cycle R i P s uP uPair hleft hright a b c)
    (ActualTripleSource.uTriple_pair13 R i P s uP uPair hleft b c a)
    (ActualTripleSource.uTriple_pair12 R i P s uPair a b c)
    (W.schemeSwap_source a b)
    (actualLocalizedFullCycleSpec_pair13 R i (s a) (s b) (s c))
  exact native_leg_of_readbacks
    (W.schemeTripleFirstOriginalMap D a b c)
    (W.schemeTripleFirstOriginalMap D b c a)
    (W.schemePatchPairLeftOriginalMap D a b)
    (W.schemePatchPairLeftOriginalMap D b a)
    (W.schemeTripleCycleIso D a b c).hom
    (W.schemeTripleFirstToPair12 D a b c)
    (W.schemeTripleFirstToPair13 D b c a)
    (W.schemeNativePairIso D a b).hom _ _ _ _
    (W.schemeTripleCycleIso_readback D a b c)
    (W.schemeTripleFirstToPair13_readback D b c a)
    (W.schemeTripleFirstToPair12_readback D a b c)
    (W.schemeNativePairIso_readback D a b) hs

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

/-! Exact native triple-pullback interface, without construction of GlueData. -/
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





theorem schemeNativeTripleMap_fac (a b c : P) :
    W.schemeNativeTripleMap D a b c ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (W.schemeNativePairIso D a b).hom :=
  glueTriplePullbackMap_fac
    (W.schemeNativePatch D) (W.schemeNativeOverlap D)
    (W.schemeNativeOverlapInclusion D) (W.schemeNativeTripleModel D)
    (W.schemeTripleFirstToPair12 D) (W.schemeTripleFirstToPair13 D)
    (W.schemeTripleFirst_intersection_isPullback D) (W.schemeTripleCycleIso D)
    (fun a b => (W.schemeNativePairIso D a b).hom)
    (W.schemeTripleCycle_native_leg D) a b c

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

/-! Exact native triple-pullback interface, without construction of GlueData. -/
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





theorem schemeNativeTripleMap_cocycle (a b c : P) :
    W.schemeNativeTripleMap D a b c ≫ W.schemeNativeTripleMap D b c a ≫
      W.schemeNativeTripleMap D c a b = 𝟙 _ :=
  glueTriplePullbackMap_cocycle
    (W.schemeNativePatch D) (W.schemeNativeOverlap D)
    (W.schemeNativeOverlapInclusion D) (W.schemeNativeTripleModel D)
    (W.schemeTripleFirstToPair12 D) (W.schemeTripleFirstToPair13 D)
    (W.schemeTripleFirst_intersection_isPullback D) (W.schemeTripleCycleIso D)
    (W.schemeTripleCycleIso_three D) a b c

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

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





theorem schemeNativeOverlapInclusion_open (a b : P) :
    IsOpenImmersion (W.schemeNativeOverlapInclusion D a b) := by
  letI : IsOpenImmersion (W.schemePairLeftBase D a b) :=
    actualLocalizedStageProductLeft_open R i (s a) (s b) D.stage
  change IsOpenImmersion (pullback.fst
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a b))
  infer_instance

theorem schemeNativeOverlapInclusion_mono (a b : P) :
    Mono (W.schemeNativeOverlapInclusion D a b) := by
  letI := W.schemeNativeOverlapInclusion_open D a b
  infer_instance

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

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





theorem schemeNativeOverlapInclusion_self_isIso (a : P) :
    IsIso (W.schemeNativeOverlapInclusion D a a) := by
  letI : IsIso (W.schemePairLeftBase D a a) :=
    actualLocalizedStageProductLeft_self_isIso R i (s a) D.stage
  change IsIso (pullback.fst
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a a))
  infer_instance

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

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





theorem schemeNativePairIso_self_hom (a : P) :
    (W.schemeNativePairIso D a a).hom = 𝟙 _ := by
  change (W.schemeCanonicalPairIso D a a).hom ≫
    (W.schemeNativePairBaseIso D a a).hom = _
  exact literalDiagonalComparison_identity
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D a a) (W.schemePairRightBase D a a)
    (W.schemeDiagonalStageLeg_eq D a)
    (actualLocalizedStageSwapSpecIso R i (s a) (s a) D.stage)
    (actualLocalizedStageSwapSpec_self R i (s a) D.stage)
    (W.schemeSwapStage_left D a a)
    (W.schemeCanonicalPairIso D a a) (W.schemeCanonicalDiagonalIso_eq D a)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas

/-! Exact native triple-pullback interface, without construction of GlueData. -/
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




def schemeNativeGlueData : Scheme.GlueData where
  J := P
  U := W.schemeNativePatch D
  V := fun ab => W.schemeNativeOverlap D ab.1 ab.2
  f := W.schemeNativeOverlapInclusion D
  f_mono := W.schemeNativeOverlapInclusion_mono D
  f_id := W.schemeNativeOverlapInclusion_self_isIso D
  t := fun a b => (W.schemeNativePairIso D a b).hom
  t_id := W.schemeNativePairIso_self_hom D
  t' := W.schemeNativeTripleMap D
  t_fac := W.schemeNativeTripleMap_fac D
  cocycle := W.schemeNativeTripleMap_cocycle D
  f_open := W.schemeNativeOverlapInclusion_open D

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
/- Focused consumer: requires preceding exact M1224 native GlueData declarations.
No nonexistent production GlueData import is introduced. -/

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


/-- This declaration is appended to the checked native GlueData focused bundle.
The target is exactly the pulled-back saturated open, never all of Spec Rj. -/
def schemeControlledNativeStructure : (W.schemeNativeGlueData D).glued ⟶
    actualControlledStageOpen R i O D.stage :=
  Multicoequalizer.desc (W.schemeNativeGlueData D).toGlueData.diagram _
    (W.schemeControlledNativePatchMap C D)
    (fun ab => W.schemeControlledNativePatchMap_compat C D ab.1 ab.2)

theorem schemeControlledNativeStructure_patch (a : C.Index) :
    (W.schemeNativeGlueData D).ι a ≫ W.schemeControlledNativeStructure C D =
      W.schemeControlledNativePatchMap C D a :=
  Multicoequalizer.π_desc (W.schemeNativeGlueData D).toGlueData.diagram _
    (W.schemeControlledNativePatchMap C D)
    (fun ab => W.schemeControlledNativePatchMap_compat C D ab.1 ab.2) a

theorem schemeControlledNativeStructure_patch_ground (a : C.Index) :
    (W.schemeNativeGlueData D).ι a ≫ W.schemeControlledNativeStructure C D ≫
      (actualControlledStageOpen R i O D.stage).ι = W.schemeNativePatchGround D a :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (actualControlledStageOpen R i O D.stage).ι)
      (W.schemeControlledNativeStructure_patch C D a)).trans
        (W.schemeControlledNativePatchMap_fac C D a))

theorem schemeControlledNativeStructure_unique
    (f : (W.schemeNativeGlueData D).glued ⟶ actualControlledStageOpen R i O D.stage)
    (hf : ∀ a, (W.schemeNativeGlueData D).ι a ≫ f = W.schemeControlledNativePatchMap C D a) :
    f = W.schemeControlledNativeStructure C D := by
  apply Multicoequalizer.hom_ext
  intro a
  exact (hf a).trans (W.schemeControlledNativeStructure_patch C D a).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
/- Focused terminal: append after M1224 and ActualControlledNativeStructure.
No nonexistent production GlueData/controlled-structure import is introduced. -/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] [IsNoetherianRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
  {U : Scheme} {A : AbelianSchemeCore U}
  {uP : ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index, Spec (.of (actualLocalizedFullRing R i ((chosenOriginalSaturatedPrincipalCover R i O).element a))) ⟶ U}
  {uPair : ∀ a b : (chosenOriginalSaturatedPrincipalCover R i O).Index,
    Spec (.of (actualLocalizedFullRing R i ((chosenOriginalSaturatedPrincipalCover R i O).element a * (chosenOriginalSaturatedPrincipalCover R i O).element b))) ⟶ U}
  {hleft : ∀ a b, Spec.map (CommRingCat.ofHom
    (actualLocalizedFullProductLeft R i ((chosenOriginalSaturatedPrincipalCover R i O).element a) ((chosenOriginalSaturatedPrincipalCover R i O).element b))) ≫ uP a = uPair a b}
  {hright : ∀ a b, Spec.map (CommRingCat.ofHom
    (actualLocalizedFullProductRight R i ((chosenOriginalSaturatedPrincipalCover R i O).element a) ((chosenOriginalSaturatedPrincipalCover R i O).element b))) ≫ uP b = uPair a b}
  {M : ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index, ActualLocalizedAbelianModel R i ((chosenOriginalSaturatedPrincipalCover R i O).element a) (A.baseChange (uP a))}
namespace ActualFinitePairWitnesses
variable (W : ActualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index (chosenOriginalSaturatedPrincipalCover R i O).element A uP uPair hleft hright M)
  (D : W.CommonStage)


/-- Terminal relative structure with the actual finite cover produced from
Noetherianity of the literal original stage. No cover/range premise remains. -/
def schemeChosenControlledNativeStructure : (W.schemeNativeGlueData D).glued ⟶
    actualControlledStageOpen R i O D.stage :=
  W.schemeControlledNativeStructure (chosenOriginalSaturatedPrincipalCover R i O) D

theorem schemeChosenControlledNativeStructure_patch
    (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (W.schemeNativeGlueData D).ι a ≫ W.schemeChosenControlledNativeStructure D =
      W.schemeControlledNativePatchMap (chosenOriginalSaturatedPrincipalCover R i O) D a :=
  W.schemeControlledNativeStructure_patch (chosenOriginalSaturatedPrincipalCover R i O) D a

theorem schemeChosenControlledNativeStructure_patch_ground
    (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (W.schemeNativeGlueData D).ι a ≫ W.schemeChosenControlledNativeStructure D ≫
      (actualControlledStageOpen R i O D.stage).ι = W.schemeNativePatchGround D a :=
  W.schemeControlledNativeStructure_patch_ground (chosenOriginalSaturatedPrincipalCover R i O) D a

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas


/-! Produce actual local models, pair witnesses and one common original stage
from the original abelian scheme and the genuinely chosen saturated cover.
This does not identify a glued model with the original scheme. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

set_option genInjectivity false in
structure OriginalChosenControlledInputs
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (A : AbelianSchemeCore O) where
  models : ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index,
    ActualLocalizedAbelianModel R i ((chosenOriginalSaturatedPrincipalCover R i O).element a)
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a))
  witnesses : ActualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index (chosenOriginalSaturatedPrincipalCover R i O).element A
    (chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap (chosenOriginalSaturatedPrincipalCover R i O).originalPairMap
    (chosenOriginalSaturatedPrincipalCover R i O).originalPair_left (chosenOriginalSaturatedPrincipalCover R i O).originalPair_right models
  commonStage : witnesses.CommonStage

theorem nonempty_originalChosenControlledInputs
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (A : AbelianSchemeCore O) :
    Nonempty (OriginalChosenControlledInputs R i O A) := by
  classical
  let M : ∀ a : (chosenOriginalSaturatedPrincipalCover R i O).Index,
      ActualLocalizedAbelianModel R i ((chosenOriginalSaturatedPrincipalCover R i O).element a)
        (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)) :=
    fun a => Classical.choice (nonempty_actualLocalizedAbelianModel R i
      ((chosenOriginalSaturatedPrincipalCover R i O).element a) (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)))
  let W : ActualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index (chosenOriginalSaturatedPrincipalCover R i O).element A
      (chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap (chosenOriginalSaturatedPrincipalCover R i O).originalPairMap
      (chosenOriginalSaturatedPrincipalCover R i O).originalPair_left (chosenOriginalSaturatedPrincipalCover R i O).originalPair_right M :=
    Classical.choice (nonempty_actualFinitePairWitnesses R i (chosenOriginalSaturatedPrincipalCover R i O).Index
      (chosenOriginalSaturatedPrincipalCover R i O).element A (chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap (chosenOriginalSaturatedPrincipalCover R i O).originalPairMap
      (chosenOriginalSaturatedPrincipalCover R i O).originalPair_left (chosenOriginalSaturatedPrincipalCover R i O).originalPair_right M)
  exact ⟨⟨M, W, Classical.choice W.nonempty_commonStage⟩⟩

/-- A choice of actual input data with no model, witness, cover or range premise. -/
def chosenOriginalControlledInputs
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (O : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (A : AbelianSchemeCore O) : OriginalChosenControlledInputs R i O A :=
  Classical.choice (nonempty_originalChosenControlledInputs R i O A)

end VasiuICM.ActualStageAtlas

/-! Append-only endpoint for the exact checked relative-base focused body.
All local model and witness data are produced from the original A. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas.OriginalControlledModel
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

abbrev inputs : OriginalChosenControlledInputs R i O A :=
  chosenOriginalControlledInputs R i O A

def stage : Under i := (inputs R i O A).commonStage.stage

/-- The actual native glued scheme from the produced original local models. -/
def scheme : Scheme :=
  ((inputs R i O A).witnesses.schemeNativeGlueData (inputs R i O A).commonStage).glued

/-- The target remains the actual pulled-back saturated open, not the whole stage. -/
def structureMap : scheme R i O A ⟶ actualControlledStageOpen R i O (stage R i O A) :=
  (inputs R i O A).witnesses.schemeChosenControlledNativeStructure
    (inputs R i O A).commonStage

def patchInclusion (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (inputs R i O A).witnesses.schemeNativePatch (inputs R i O A).commonStage a ⟶
      scheme R i O A :=
  ((inputs R i O A).witnesses.schemeNativeGlueData (inputs R i O A).commonStage).ι a

theorem structureMap_patch (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    patchInclusion R i O A a ≫ structureMap R i O A =
      (inputs R i O A).witnesses.schemeControlledNativePatchMap
        (chosenOriginalSaturatedPrincipalCover R i O) (inputs R i O A).commonStage a :=
  (inputs R i O A).witnesses.schemeChosenControlledNativeStructure_patch
    (inputs R i O A).commonStage a

theorem structureMap_patch_ground (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    patchInclusion R i O A a ≫ structureMap R i O A ≫
      (actualControlledStageOpen R i O (stage R i O A)).ι =
        (inputs R i O A).witnesses.schemeNativePatchGround (inputs R i O A).commonStage a :=
  (inputs R i O A).witnesses.schemeChosenControlledNativeStructure_patch_ground
    (inputs R i O A).commonStage a

end VasiuICM.ActualStageAtlas.OriginalControlledModel
/- Append after OriginalControlledModel's produced output; all inputs are fixed
by the original A, not supplied local models or witnesses. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas.OriginalControlledModel
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

def patchStructure (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  pullback.snd ((inputs R i O A).models a).model.hom
    ((inputs R i O A).witnesses.schemePatchBaseMap (inputs R i O A).commonStage a)

def patchFullMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i
    ((chosenOriginalSaturatedPrincipalCover R i O).element a) (stage R i O A)))

def patchFullIso (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    pullback (patchStructure R i O A a) (patchFullMap R i O A a) ≅
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier :=
  (inputs R i O A).witnesses.schemePatchFullIso (inputs R i O A).commonStage a

def patchOriginalMap (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).carrier ⟶
      (inputs R i O A).witnesses.schemeNativePatch (inputs R i O A).commonStage a :=
  (inputs R i O A).witnesses.schemePatchOriginalMap (inputs R i O A).commonStage a

theorem patchFullIso_over (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    (patchFullIso R i O A a).inv ≫ pullback.snd _ _ =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom :=
  (inputs R i O A).witnesses.schemePatchFullIso_over (inputs R i O A).commonStage a

theorem patchOriginalMap_original (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    patchOriginalMap R i O A a ≫
      pullback.fst ((inputs R i O A).models a).model.hom
        ((inputs R i O A).witnesses.schemePatchBaseMap (inputs R i O A).commonStage a) =
      ((inputs R i O A).models a).originalMap :=
  (inputs R i O A).witnesses.schemePatchOriginalMap_original (inputs R i O A).commonStage a

theorem patchOriginalMap_ground (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    patchOriginalMap R i O A a ≫ patchStructure R i O A a =
      (A.baseChange ((chosenOriginalSaturatedPrincipalCover R i O).originalPatchMap a)).hom ≫
        patchFullMap R i O A a :=
  (inputs R i O A).witnesses.schemePatchOriginalMap_ground (inputs R i O A).commonStage a

theorem patchOriginalMap_eq (a : (chosenOriginalSaturatedPrincipalCover R i O).Index) :
    patchOriginalMap R i O A a = (patchFullIso R i O A a).inv ≫ pullback.fst _ _ := rfl

end VasiuICM.ActualStageAtlas.OriginalControlledModel
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas.OriginalControlledModel
open StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

abbrev cover := chosenOriginalSaturatedPrincipalCover R i O
abbrev fullBase := (originalControlledFullOpen R i O).toScheme
abbrev beta := originalControlledFullStageMap R i O (stage R i O A)
abbrev nu := originalControlledFullInclusion R i O

def fullModel := pullback (structureMap R i O A) (beta R i O A)
def originalRestriction := A.baseChange (nu R i O)
def nativeComponent (a : (cover R i O).Index) :=
  pullback (pullback.fst (structureMap R i O A) (beta R i O A)) (patchInclusion R i O A a)
def originalComponent (a : (cover R i O).Index) :=
  pullback (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a)

theorem patchStructure_factor (a : (cover R i O).Index) :
    patchInclusion R i O A a ≫ structureMap R i O A =
      patchStructure R i O A a ≫ (cover R i O).controlledStagePatchMap (stage R i O A) a :=
  (structureMap_patch R i O A a).trans
    ((inputs R i O A).witnesses.schemeControlledNativePatchMap_factor
      (cover R i O) (inputs R i O A).commonStage a)

def nativeComponentIso (a : (cover R i O).Index) :
    nativeComponent R i O A a ≅ pullback (patchStructure R i O A a) (patchFullMap R i O A a) :=
  nativeCoverComponentIso (structureMap R i O A) (beta R i O A)
    (patchInclusion R i O A a) (patchStructure R i O A a)
    ((cover R i O).controlledStagePatchMap (stage R i O A) a)
    ((cover R i O).controlledFullPatchMap a) (patchFullMap R i O A a)
    (patchStructure_factor R i O A a)
    ((cover R i O).controlledPatch_isPullback (stage R i O A) a)

def originalComponentIso (a : (cover R i O).Index) :
    originalComponent R i O A a ≅
      (A.baseChange ((cover R i O).originalPatchMap a)).carrier :=
  localizedRefinedModelFullIso A.hom (nu R i O)
    ((cover R i O).controlledFullPatchMap a) ((cover R i O).originalPatchMap a)
    ((cover R i O).controlledFullPatchMap_original a)

def localComparison (a : (cover R i O).Index) :
    nativeComponent R i O A a ≅ originalComponent R i O A a :=
  nativeComponentIso R i O A a ≪≫ patchFullIso R i O A a ≪≫
    (originalComponentIso R i O A a).symm

def localForward (a : (cover R i O).Index) :
    nativeComponent R i O A a ⟶ (originalRestriction R i O A).carrier :=
  (localComparison R i O A a).hom ≫ pullback.fst _ _
def localInverse (a : (cover R i O).Index) :
    originalComponent R i O A a ⟶ fullModel R i O A :=
  (localComparison R i O A a).inv ≫ pullback.fst _ _

end VasiuICM.ActualStageAtlas.OriginalControlledModel

namespace VasiuICM.ActualStageAtlas.OriginalControlledModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem nativeComponentIso_patch (a : (cover R i O).Index) :
    (nativeComponentIso R i O A a).hom ≫ pullback.fst _ _ =
      pullback.snd (pullback.fst (structureMap R i O A) (beta R i O A))
        (patchInclusion R i O A a) :=
  nativeCoverComponentIso_fst _ _ _ _ _ _ _ _ _

theorem nativeComponentIso_full (a : (cover R i O).Index) :
    (nativeComponentIso R i O A a).hom ≫ pullback.snd _ _ ≫
      (cover R i O).controlledFullPatchMap a =
      pullback.fst (pullback.fst (structureMap R i O A) (beta R i O A))
        (patchInclusion R i O A a) ≫ pullback.snd (structureMap R i O A) (beta R i O A) :=
  nativeCoverComponentIso_snd_ka _ _ _ _ _ _ _ _ _

theorem originalComponentIso_original (a : (cover R i O).Index) :
    (originalComponentIso R i O A a).hom ≫ pullback.fst A.hom
      ((cover R i O).originalPatchMap a) =
      pullback.fst (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a) ≫
        pullback.fst A.hom (nu R i O) :=
  localizedRefinedModelFullIso_hom_fst _ _ _ _ _

theorem originalComponentIso_full (a : (cover R i O).Index) :
    (originalComponentIso R i O A a).hom ≫
      (A.baseChange ((cover R i O).originalPatchMap a)).hom =
      pullback.snd (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a) :=
  localizedRefinedModelFullIso_hom_snd _ _ _ _ _

end VasiuICM.ActualStageAtlas.OriginalControlledModel

namespace VasiuICM.ActualStageAtlas.OriginalControlledModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (i : ThreeDivisibleUnitDrinfeldLevel R)
  (O : (originalPrescribedDrinfeldLimitScheme R).Opens) (A : AbelianSchemeCore O)

theorem originalComponentIso_inv_base (a : (cover R i O).Index) :
    (originalComponentIso R i O A a).inv ≫
      (pullback.fst (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a) ≫
        (originalRestriction R i O A).hom) =
      (A.baseChange ((cover R i O).originalPatchMap a)).hom ≫
        (cover R i O).controlledFullPatchMap a :=
  (Category.assoc _ _ _).symm.trans
    (genericPullbackGroundComposition (originalRestriction R i O A).hom
      ((cover R i O).controlledFullPatchMap a) (originalComponentIso R i O A a)
      (A.baseChange ((cover R i O).originalPatchMap a)).hom
      (localizedRefinedModelFullIso_inv_snd _ _ _ _ _))

theorem localComparison_over (a : (cover R i O).Index) :
    (localComparison R i O A a).hom ≫
      (pullback.fst (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a) ≫
        (originalRestriction R i O A).hom) =
      pullback.fst (pullback.fst (structureMap R i O A) (beta R i O A))
        (patchInclusion R i O A a) ≫ pullback.snd (structureMap R i O A) (beta R i O A) :=
  CategoryTheory.localComparison_hom_base
    (nativeComponentIso R i O A a) (patchFullIso R i O A a) (originalComponentIso R i O A a)
    _ _ _ _ ((cover R i O).controlledFullPatchMap a)
    (nativeComponentIso_full R i O A a) (patchFullIso_over R i O A a)
    (originalComponentIso_inv_base R i O A a)

theorem localForward_over (a : (cover R i O).Index) :
    localForward R i O A a ≫ (originalRestriction R i O A).hom =
      pullback.fst (pullback.fst (structureMap R i O A) (beta R i O A))
        (patchInclusion R i O A a) ≫ pullback.snd (structureMap R i O A) (beta R i O A) :=
  (Category.assoc _ _ _).trans (localComparison_over R i O A a)

theorem localInverse_over (a : (cover R i O).Index) :
    localInverse R i O A a ≫ pullback.snd (structureMap R i O A) (beta R i O A) =
      pullback.fst (originalRestriction R i O A).hom ((cover R i O).controlledFullPatchMap a) ≫
        (originalRestriction R i O A).hom :=
  (Category.assoc _ _ _).trans
    (((localComparison R i O A a).inv_comp_eq).mpr (localComparison_over R i O A a).symm)

end VasiuICM.ActualStageAtlas.OriginalControlledModel
#print axioms VasiuICM.ActualStageAtlas.OriginalControlledModel.localComparison
#print axioms VasiuICM.ActualStageAtlas.OriginalControlledModel.localForward_over
#print axioms VasiuICM.ActualStageAtlas.OriginalControlledModel.localInverse_over
