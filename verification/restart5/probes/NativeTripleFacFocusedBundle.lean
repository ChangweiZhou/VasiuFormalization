import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleReadback
import RequestProject.Vasiu.ActualFiniteSchemeNativePairReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleToPair12Readback
import RequestProject.Vasiu.ActualFiniteSchemeTripleToPair13Readback
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstEpi
import RequestProject.Vasiu.ActualLocalizedCycleSpecPairLegs
import RequestProject.Vasiu.ActualFiniteNativeTripleData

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
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycle_native_leg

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
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativeTripleMap_fac
