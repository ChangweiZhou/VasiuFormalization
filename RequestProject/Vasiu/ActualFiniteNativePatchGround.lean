import RequestProject.Vasiu.ActualFiniteNativeTripleData
import RequestProject.Vasiu.ActualFiniteSchemeNativePairData
import RequestProject.Vasiu.ActualFiniteSchemePairGround
import RequestProject.Vasiu.ActualLocalizedProductGroundCompatibility
import RequestProject.Reuse.LiteralNativePairGround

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





def schemeNativePatchGround (a : P) :
    W.schemeNativePatch D a ⟶ Spec (.of (actualStageRing R D.stage.right)) :=
  pullback.snd (M a).model.hom (W.schemePatchBaseMap D a) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R D.stage.right)
      (actualLocalizedStageRing R i (s a) D.stage)))

theorem schemeNativePatchGround_compat (a b : P) :
    W.schemeNativeOverlapInclusion D a b ≫ W.schemeNativePatchGround D a =
      (W.schemeNativePairIso D a b).hom ≫ W.schemeNativeOverlapInclusion D b a ≫
        W.schemeNativePatchGround D b := by
  exact literalNativePair_ground
    (pullback.snd (M a).model.hom (W.schemePatchBaseMap D a))
    (pullback.snd (M b).model.hom (W.schemePatchBaseMap D b))
    (W.schemePairLeftBase D a b) (W.schemePairRightBase D a b)
    (W.schemePairLeftBase D b a) _ _
    (W.schemeCanonicalPairIso D a b) (W.schemeCanonicalPairIso_ground D a b)
    (actualLocalizedStageSwapSpecIso R i (s b) (s a) D.stage)
    (W.schemeSwapStage_left D a b)
    ((actualLocalizedStageProductLeft_ground R i (s a) (s b) D.stage).trans
      (actualLocalizedStageProductRight_ground R i (s a) (s b) D.stage).symm)

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemeNativePatchGround_compat
