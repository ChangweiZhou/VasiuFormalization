import RequestProject.Vasiu.ActualFiniteSchemeSwapSource
import RequestProject.Reuse.LiteralNormalizedOverlap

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


/-- Pull the reverse pair along the ACTUAL swap to obtain a map from the
right ab pullback to the left ab pullback, on the same original stage. -/
def schemeSwappedReverseIso (a b : P) :=
  LiteralNormalizedOverlap.iso
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (W.schemePairLeftBase D b a) (W.schemePairRightBase D b a)
    (W.schemeSwapStageMap D a b)
    (W.schemePairRightBase D a b) (W.schemePairLeftBase D a b)
    (W.schemeSwapStage_left D a b) (W.schemeSwapStage_right D a b)
    (W.schemeCanonicalPairIso D b a) (W.schemeCanonicalPairIso_ground D b a)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
