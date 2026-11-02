import RequestProject.Reuse.TransportedThreeCycleEpi
import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleReadback
import RequestProject.Vasiu.ActualTripleCyclicOriginalCycle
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



/-- The actual cyclic model comparisons form a three-cycle, reflected from
its original-A source and not asserted as additional coherence data. -/
theorem schemeTripleCycleIso_three (a b c : P) :
    (W.schemeTripleCycleIso D a b c).hom ≫
      (W.schemeTripleCycleIso D b c a).hom ≫
      (W.schemeTripleCycleIso D c a b).hom = 𝟙 _ := by
  letI := W.schemeTripleFirstOriginalMap_epi D a b c
  exact CategoryTheory.transported_threeCycle_of_epi
    (W.schemeTripleFirstOriginalMap D a b c)
    (W.schemeTripleFirstOriginalMap D b c a)
    (W.schemeTripleFirstOriginalMap D c a b)
    (W.schemeTripleCycleIso D a b c).hom
    (W.schemeTripleCycleIso D b c a).hom
    (W.schemeTripleCycleIso D c a b).hom
    (ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright a b c)
    (ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright b c a)
    (ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright c a b)
    (W.schemeTripleCycleIso_readback D a b c)
    (W.schemeTripleCycleIso_readback D b c a)
    (W.schemeTripleCycleIso_readback D c a b)
    (ActualTripleSource.cycleOriginalMap_three R i P s A uP uPair hleft hright a b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
