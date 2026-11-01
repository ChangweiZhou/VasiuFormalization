import RequestProject.Vasiu.ActualFiniteSchemeTripleFirstCartesian
import RequestProject.Vasiu.CanonicalLocalizedProjectionFpqc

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


theorem schemeTripleFirstOriginalMap_epi (a b c : P) :
    Epi (W.schemeTripleFirstOriginalMap D a b c) := by
  have hb := actualLocalizedCanonicalProjection_fpqc R i ((s a*s b)*s c) D.stage
  letI : Flat (ActualTripleSource.fullProjection R i P s D.stage a b c) := hb.1
  letI : Surjective (ActualTripleSource.fullProjection R i P s D.stage a b c) := hb.2.1
  exact baseChangeWord_epi_of_isPullback (W.schemeTripleFirstOriginalMap_cartesian D a b c)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
