import RequestProject.Vasiu.ActualFiniteSchemeTripleCycleBaseReadback
import RequestProject.Vasiu.ActualTripleCyclicOriginalPatchReadback
import RequestProject.Vasiu.ActualFiniteSchemeTripleSecondOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleSecondGroundProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstOriginalProjection
import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstGroundProjection
import RequestProject.Vasiu.ActualFiniteSchemeTriplePair12Readback
import RequestProject.Vasiu.ActualLocalizedCycleSpecNaturality
import RequestProject.Reuse.LiteralDoublePullbackReadback

/-! Exact same-original-A readbacks for the literal cyclic carrier map. -/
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



theorem schemeTripleCycleIso_readback (a b c : P) :
    W.schemeTripleFirstOriginalMap D a b c ≫ (W.schemeTripleCycleIso D a b c).hom =
    ActualTripleSource.cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      W.schemeTripleFirstOriginalMap D b c a := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (W.schemeTripleCycleBaseIso D a b c).hom)
      (W.schemeTriplePair12Iso_readback D a b c)).trans
      (W.schemeTripleCycleBaseIso_readback D a b c))

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeTripleCycleIso_readback
