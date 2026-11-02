import RequestProject.Vasiu.ActualFiniteNativeLegLeftWordReadback
import RequestProject.Vasiu.ActualFiniteNativeLegRightWordReadback
import RequestProject.Vasiu.ActualTripleCyclicNativeSourceSquare
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstEpi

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



/- Metadata only: exact theorem name excluded from automatic premise suggestions. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeTripleCycle_native_leg"

theorem schemeTripleCycle_native_leg (a b c : P) :
    (W.schemeTripleCycleIso D a b c).hom ≫ W.schemeTripleFirstToPair13 D b c a =
      W.schemeTripleFirstToPair12 D a b c ≫ (W.schemeNativePairIso D a b).hom := by
  letI : Epi (W.schemeTripleFirstOriginalMap D a b c) :=
    W.schemeTripleFirstOriginalMap_epi D a b c
  apply (cancel_epi (W.schemeTripleFirstOriginalMap D a b c)).mp
  exact (W.schemeTripleCycle_pair13_word_readback D a b c).trans
    ((congrArg (fun f => f ≫ W.schemePatchPairLeftOriginalMap D b a)
      (ActualTripleSource.cycleOriginalMap_nativePair_square
        R i P s A uP uPair hleft hright a b c)).trans
      (W.schemeTriplePair12_nativePair_word_readback D a b c).symm)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
