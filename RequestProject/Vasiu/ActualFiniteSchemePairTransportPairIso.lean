import RequestProject.Vasiu.ActualFiniteSchemePairTransportData
import RequestProject.Reuse.SchemeOverlapPullbackIso

/-! Exact declaration split of the no-auto-reassoc transport candidate.
Literal schemes and original-source readbacks are unchanged. Group reflection remains separate. -/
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


def schemeTransportedPairIso (a b : P) :=
  SchemeOverlap.pullbackIso (W.schemePairLeftStageHom D a b)
    (W.schemePairRightStageHom D a b)
    (W.pair a b).overlap.iso (W.pair a b).overlap.ground
    (W.schemePairToCommonBaseMap D a b)

theorem schemeTransportedPairIso_readback (a b : P) :
    W.schemeTransportedLeftOriginalMap D a b ≫ (W.schemeTransportedPairIso D a b).hom =
      W.schemeTransportedRightOriginalMap D a b :=
  SchemeOverlap.lift_hom_readback _ _ _ _ _ _ _ _ _ _
    (W.pair a b).overlap.hom_original_readback

theorem schemeTransportedPairIso_inv_readback (a b : P) :
    W.schemeTransportedRightOriginalMap D a b ≫ (W.schemeTransportedPairIso D a b).inv =
      W.schemeTransportedLeftOriginalMap D a b :=
  SchemeOverlap.lift_inv_readback _ _ _ _ _ _ _ _ _ _
    (W.pair a b).overlap.hom_original_readback


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
