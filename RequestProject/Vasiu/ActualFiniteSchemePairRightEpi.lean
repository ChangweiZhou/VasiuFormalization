import RequestProject.Vasiu.ActualFiniteSchemePairRightCartesian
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


theorem schemePatchPairRightOriginalMap_epi (a b : P) :
    Epi (W.schemePatchPairRightOriginalMap D a b) := by
  have hb := actualLocalizedCanonicalProjection_fpqc R i (s a*s b) D.stage
  letI : Flat (W.schemePairFullMap D a b) := hb.1
  letI : Surjective (W.schemePairFullMap D a b) := hb.2.1
  exact baseChangeWord_epi_of_isPullback (W.schemePatchPairRightOriginalMap_cartesian D a b)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
