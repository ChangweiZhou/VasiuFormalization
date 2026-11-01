import RequestProject.Vasiu.ActualFiniteSchemePairScalars
import RequestProject.Vasiu.ActualPairSchemeOverlapOriginalReadbacks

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


def schemePairLeftStageHom (_D : W.CommonStage) (a b : P) :=
  pullback.snd (actualPairSchemeLeftHom (M a) (M b) (W.pair a b).common)
    (actualLocalizedRefinedProjection R i (s a*s b) (W.pair a b).common.stage
      (actualLocalizedIdentityIndex R i (W.pair a b).common.stage) (W.pair a b).overlap.later)

theorem schemePairLeftOriginal_ground (a b : P) :
    (W.pair a b).overlap.leftOriginalMap ≫ W.schemePairLeftStageHom D a b =
      (A.baseChange (uPair a b)).hom ≫ (W.pair a b).refinement.fullMap := by
  dsimp only [schemePairLeftStageHom, ActualPairSchemeOverlap.leftOriginalMap]
  simp only [Category.assoc, actualLocalizedRefinedObjectMap, localizedTailPullbackMap,
    pullback.map, pullback.lift_snd]
  dsimp only [actualPairSchemeLeftHom]
  rw [← Category.assoc, actualPairOverLeftOriginalMap_ground]
  rfl

def schemeTransportedLeftOriginalMap (a b : P) :=
  pullback.lift (f := W.schemePairLeftStageHom D a b)
    (g := W.schemePairToCommonBaseMap D a b) (W.pair a b).overlap.leftOriginalMap
    ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b)
    (by rw [Category.assoc, W.schemePairToCommonFull_square D a b]
        exact W.schemePairLeftOriginal_ground D a b)

def schemePairRightStageHom (_D : W.CommonStage) (a b : P) :=
  pullback.snd (actualPairSchemeRightHom (M a) (M b) (W.pair a b).common)
    (actualLocalizedRefinedProjection R i (s a*s b) (W.pair a b).common.stage
      (actualLocalizedIdentityIndex R i (W.pair a b).common.stage) (W.pair a b).overlap.later)

theorem schemePairRightOriginal_ground (a b : P) :
    (W.pair a b).overlap.rightOriginalMap ≫ W.schemePairRightStageHom D a b =
      (A.baseChange (uPair a b)).hom ≫ (W.pair a b).refinement.fullMap := by
  dsimp only [schemePairRightStageHom, ActualPairSchemeOverlap.rightOriginalMap]
  simp only [Category.assoc, actualLocalizedRefinedObjectMap, localizedTailPullbackMap,
    pullback.map, pullback.lift_snd]
  dsimp only [actualPairSchemeRightHom]
  rw [← Category.assoc, actualPairOverRightOriginalMap_ground]
  rfl

def schemeTransportedRightOriginalMap (a b : P) :=
  pullback.lift (f := W.schemePairRightStageHom D a b)
    (g := W.schemePairToCommonBaseMap D a b) (W.pair a b).overlap.rightOriginalMap
    ((A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b)
    (by rw [Category.assoc, W.schemePairToCommonFull_square D a b]
        exact W.schemePairRightOriginal_ground D a b)


theorem schemeTransportedLeftOriginalMap_fst (a b : P) :
    W.schemeTransportedLeftOriginalMap D a b ≫
      pullback.fst (W.schemePairLeftStageHom D a b) (W.schemePairToCommonBaseMap D a b) =
      (W.pair a b).overlap.leftOriginalMap := by
  exact pullback.lift_fst _ _ _

theorem schemeTransportedLeftOriginalMap_ground (a b : P) :
    W.schemeTransportedLeftOriginalMap D a b ≫
      pullback.snd (W.schemePairLeftStageHom D a b) (W.schemePairToCommonBaseMap D a b) =
      (A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b := by
  exact pullback.lift_snd _ _ _

theorem schemeTransportedRightOriginalMap_fst (a b : P) :
    W.schemeTransportedRightOriginalMap D a b ≫
      pullback.fst (W.schemePairRightStageHom D a b) (W.schemePairToCommonBaseMap D a b) =
      (W.pair a b).overlap.rightOriginalMap := by
  exact pullback.lift_fst _ _ _

theorem schemeTransportedRightOriginalMap_ground (a b : P) :
    W.schemeTransportedRightOriginalMap D a b ≫
      pullback.snd (W.schemePairRightStageHom D a b) (W.schemePairToCommonBaseMap D a b) =
      (A.baseChange (uPair a b)).hom ≫ W.schemePairFullMap D a b := by
  exact pullback.lift_snd _ _ _


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
