import RequestProject.Vasiu.ActualFiniteSchemeTriplePair12Readback
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair13Readback
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair23Readback
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstEpi

/-! Actual triple cocycle from the three original-A readbacks.
No coherence is assumed: each readback is to the same original A restricted
to the literal triple overlap. -/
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


/-- On each literal triple overlap, the actual normalized pair comparisons
satisfy the cocycle at the same original common stage D. -/
theorem schemeTriplePairIso_cocycle (a b c : P) :
    W.schemeTriplePair12Iso D a b c ≪≫ W.schemeTriplePair23Iso D a b c =
      W.schemeTriplePair13Iso D a b c := by
  letI := W.schemeTripleFirstOriginalMap_epi D a b c
  exact CategoryTheory.three_iso_cocycle_of_readbacks
    (W.schemeTripleFirstOriginalMap D a b c)
    (W.schemeTripleSecondOriginalMap D a b c)
    (W.schemeTripleThirdOriginalMap D a b c)
    (W.schemeTriplePair12Iso D a b c)
    (W.schemeTriplePair23Iso D a b c)
    (W.schemeTriplePair13Iso D a b c)
    (W.schemeTriplePair12Iso_readback D a b c)
    (W.schemeTriplePair23Iso_readback D a b c)
    (W.schemeTriplePair13Iso_readback D a b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTriplePairIso_cocycle
