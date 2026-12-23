import RequestProject.Vasiu.ActualFinitePairWitnessStage
import RequestProject.Vasiu.ActualPairIncidenceScalarNaturality

/-! Concrete finite scalar triangles for skinny scheme overlap witnesses. -/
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


def schemePatchRingMap (a : P) :=
  actualLocalizedRefinedToOriginalStage R i (s a) (M a).atlas.model.modelStage
    (M a).atlas.model.refinement (M a).refinement (D.patchToCommon a)

def schemePatchBaseMap (a : P) := Spec.map (CommRingCat.ofHom (W.schemePatchRingMap D a))

def schemePairLeftBase (a b : P) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (s a) (s b) D.stage))
def schemePairRightBase (a b : P) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s a) (s b) D.stage))
def schemePairFullMap (a b : P) :=
  Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i (s a*s b) D.stage))

def schemePairToCommonRingMap (a b : P) :=
  actualLocalizedRefinedToOriginalStage R i (s a*s b)
    (W.pair a b).refinement.common.stage (W.pair a b).refinement.identityIndex
    (W.pair a b).refinement.later (D.pairToCommon (a,b))

def schemePairToCommonBaseMap (a b : P) :=
  Spec.map (CommRingCat.ofHom (W.schemePairToCommonRingMap D a b))

theorem schemePairLeftFourTwo_scalar (a b : P) :
    ((W.schemePairToCommonBaseMap D a b ≫ (W.pair a b).refinement.baseMap) ≫
      canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).refinement.common.stage) ≫
      Spec.map (CommRingCat.ofHom (W.pair a b).refinement.common.firstProductMap) =
    W.schemePairLeftBase D a b ≫ W.schemePatchBaseMap D a := by
  have hr := actualPairLeft_incidence_naturality R i (s a) (s b)
    (M a).atlas.model.modelStage (M a).atlas.model.refinement (M a).refinement
    (W.pair a b).refinement.common.stage (W.pair a b).refinement.later D.stage
    (W.pair a b).refinement.common.first (D.pairToCommon (a,b)) (D.patchToCommon a)
    (D.triangle (.inl (a,b)))
  change ((Spec.map (CommRingCat.ofHom (W.schemePairToCommonRingMap D a b)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedLaterMap R
      (W.pair a b).refinement.common.stage.right
      (actualLocalizedRebasedElement R i (s a*s b) (W.pair a b).refinement.common.stage)
      (W.pair a b).refinement.identityIndex (W.pair a b).refinement.later))) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedIdentityEquiv R i (s a*s b)
      (W.pair a b).refinement.common.stage).toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (W.pair a b).refinement.common.firstProductMap) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i (s a) (s b) D.stage)) ≫
    Spec.map (CommRingCat.ofHom (W.schemePatchRingMap D a))
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  simpa only [schemePairToCommonRingMap, schemePatchRingMap,
    ActualLocalizedAbelianCommonStage.firstProductMap,
    ActualLocalizedAbelianCommonStage.firstMap, actualPairNormalizedRefinementMap,
    RingHom.comp_assoc] using! hr


theorem schemePairRightFourTwo_scalar (a b : P) :
    ((W.schemePairToCommonBaseMap D a b ≫ (W.pair a b).refinement.baseMap) ≫
      canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).refinement.common.stage) ≫
      Spec.map (CommRingCat.ofHom (W.pair a b).refinement.common.secondProductMap) =
    W.schemePairRightBase D a b ≫ W.schemePatchBaseMap D b := by
  have hr := actualPairRight_incidence_naturality R i (s a) (s b)
    (M b).atlas.model.modelStage (M b).atlas.model.refinement (M b).refinement
    (W.pair a b).refinement.common.stage (W.pair a b).refinement.later D.stage
    (W.pair a b).refinement.common.second (D.pairToCommon (a,b)) (D.patchToCommon b)
    (D.triangle (.inr (a,b)))
  change ((Spec.map (CommRingCat.ofHom (W.schemePairToCommonRingMap D a b)) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedLaterMap R
      (W.pair a b).refinement.common.stage.right
      (actualLocalizedRebasedElement R i (s a*s b) (W.pair a b).refinement.common.stage)
      (W.pair a b).refinement.identityIndex (W.pair a b).refinement.later))) ≫
    Spec.map (CommRingCat.ofHom (actualLocalizedIdentityEquiv R i (s a*s b)
      (W.pair a b).refinement.common.stage).toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (W.pair a b).refinement.common.secondProductMap) =
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductRight R i (s a) (s b) D.stage)) ≫
    Spec.map (CommRingCat.ofHom (W.schemePatchRingMap D b))
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  simpa only [schemePairToCommonRingMap, schemePatchRingMap,
    ActualLocalizedAbelianCommonStage.secondProductMap,
    ActualLocalizedAbelianCommonStage.secondMap, actualPairNormalizedRefinementMap,
    RingHom.comp_assoc] using! hr


theorem schemePairToCommonFull_square (a b : P) :
    W.schemePairFullMap D a b ≫ W.schemePairToCommonBaseMap D a b =
      (W.pair a b).refinement.fullMap := by
  dsimp only [schemePairFullMap,schemePairToCommonBaseMap]
  rw [← Spec.map_comp]
  change Spec.map _ = Spec.map _
  congr 1
  apply CommRingCat.hom_ext
  exact actualLocalizedRefinedToOriginalStage_full R i (s a*s b)
    (W.pair a b).refinement.common.stage (W.pair a b).refinement.identityIndex
    (W.pair a b).refinement.later (D.pairToCommon (a,b))

theorem schemePairLeft_full_patch_square (a b : P) :
    W.schemePairFullMap D a b ≫ W.schemePairLeftBase D a b ≫ W.schemePatchBaseMap D a =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
        actualLocalizedFullToRefined R i (s a) (M a).atlas.model.modelStage
          (M a).atlas.model.refinement (M a).refinement := by
  have hr : (actualLocalizedStageToFull R i (s a*s b) D.stage).comp
      ((actualLocalizedStageProductLeft R i (s a) (s b) D.stage).comp
        (W.schemePatchRingMap D a)) =
      (actualLocalizedFullProductLeft R i (s a) (s b)).comp
        (actualLocalizedRefinedToFull R i (s a) (M a).atlas.model.modelStage
          (M a).atlas.model.refinement (M a).refinement) := by
    rw [← RingHom.comp_assoc, actualLocalizedStageProductLeft_full, RingHom.comp_assoc]
    exact congrArg (fun f => (actualLocalizedFullProductLeft R i (s a) (s b)).comp f)
      (actualLocalizedRefinedToOriginalStage_full R i (s a)
        (M a).atlas.model.modelStage (M a).atlas.model.refinement (M a).refinement
        (D.patchToCommon a))
  dsimp only [schemePairFullMap, schemePairLeftBase, schemePatchBaseMap,
    actualLocalizedFullToRefined]
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact hr

theorem schemePairRight_full_patch_square (a b : P) :
    W.schemePairFullMap D a b ≫ W.schemePairRightBase D a b ≫ W.schemePatchBaseMap D b =
      Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
        actualLocalizedFullToRefined R i (s b) (M b).atlas.model.modelStage
          (M b).atlas.model.refinement (M b).refinement := by
  have hr : (actualLocalizedStageToFull R i (s a*s b) D.stage).comp
      ((actualLocalizedStageProductRight R i (s a) (s b) D.stage).comp
        (W.schemePatchRingMap D b)) =
      (actualLocalizedFullProductRight R i (s a) (s b)).comp
        (actualLocalizedRefinedToFull R i (s b) (M b).atlas.model.modelStage
          (M b).atlas.model.refinement (M b).refinement) := by
    rw [← RingHom.comp_assoc, actualLocalizedStageProductRight_full, RingHom.comp_assoc]
    exact congrArg (fun f => (actualLocalizedFullProductRight R i (s a) (s b)).comp f)
      (actualLocalizedRefinedToOriginalStage_full R i (s b)
        (M b).atlas.model.modelStage (M b).atlas.model.refinement (M b).refinement
        (D.patchToCommon b))
  dsimp only [schemePairFullMap, schemePairRightBase, schemePatchBaseMap,
    actualLocalizedFullToRefined]
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact hr

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePairLeftFourTwo_scalar
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePairRightFourTwo_scalar
#print axioms VasiuICM.ActualStageAtlas.ActualFinitePairWitnesses.schemePairToCommonFull_square
