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
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeGlueData
