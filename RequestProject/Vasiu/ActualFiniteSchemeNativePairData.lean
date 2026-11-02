import RequestProject.Reuse.LiteralBaseIsoRestriction
import RequestProject.Vasiu.ActualFiniteSchemeSwapSource
import RequestProject.Vasiu.ActualFiniteSchemePairPatchReadback

/-! Literal native pair transition and its original-source certificates. -/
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




def schemeNativePairBaseIso (a b : P) :=
  literalBaseIsoRestriction
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (W.schemePairRightBase D a b) (W.schemePairLeftBase D b a)
    (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage)
    (W.schemeSwapStage_left D a b)

/-- The native transition really lands in the left carrier for the reversed pair. -/
def schemeNativePairIso (a b : P) :=
  W.schemeCanonicalPairIso D a b ≪≫ W.schemeNativePairBaseIso D a b

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePairBaseIso
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePairIso
