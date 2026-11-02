import RequestProject.Reuse.TwoArrowReadback
import RequestProject.Vasiu.ActualFiniteSchemeNativePairReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleToPair12Readback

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



/- Exact-name metadata exclusion: automatic premise suggestions only; logical declaration unchanged. -/
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeTriplePair12_nativePair_word_readback"

theorem schemeTriplePair12_nativePair_word_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫
      (W.schemeTripleFirstToPair12 D a b c ≫ (W.schemeNativePairIso D a b).hom) =
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b)
        (ActualTripleSource.fullPair12 R i P s a b c)
        (ActualTripleSource.uTriple_pair12 R i P s uPair a b c) ≫
      W.schemeSwapOriginalMap a b) ≫ W.schemePatchPairLeftOriginalMap D b a :=
  twoArrowReadback
    (W.schemeTripleFirstOriginalMap D a b c)
    (W.schemePatchPairLeftOriginalMap D a b)
    (W.schemePatchPairLeftOriginalMap D b a)
    (W.schemeTripleFirstToPair12 D a b c)
    (W.schemeNativePairIso D a b).hom
    (SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver
        (ActualTripleSource.uTriple R i P s uPair a b c) (uPair a b)
        (ActualTripleSource.fullPair12 R i P s a b c)
        (ActualTripleSource.uTriple_pair12 R i P s uPair a b c))
    (W.schemeSwapOriginalMap a b)
    (W.schemeTripleFirstToPair12_readback D a b c)
    (W.schemeNativePairIso_readback D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
