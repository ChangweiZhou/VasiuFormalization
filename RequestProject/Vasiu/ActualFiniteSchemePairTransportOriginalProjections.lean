import RequestProject.Vasiu.ActualFiniteSchemePairTransportData

/-! Exact declaration split of the no-auto-reassoc transport candidate.
Literal schemes and original-source readbacks are unchanged. Group reflection remains separate. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v
namespace VasiuICM
private theorem finitePair_whisker_comp_eq {C : Type u} [Category.{v} C]
    {X Y Z T : C} (f : X ⟶ Y) (g : Y ⟶ Z) (q : X ⟶ Z)
    (h : f ≫ g = q) (k : Z ⟶ T) : f ≫ g ≫ k = q ≫ k :=
  (Category.assoc f g k).symm.trans (congrArg (fun a => a ≫ k) h)
end VasiuICM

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


/-- The transported original source still projects to the original patch map,
not to a separately chosen comparison map. -/
theorem schemeTransportedLeftOriginalMap_original (a b : P) :
    W.schemeTransportedLeftOriginalMap D a b ≫
      pullback.fst (W.schemePairLeftStageHom D a b) (W.schemePairToCommonBaseMap D a b) ≫
      pullback.fst (actualPairSchemeLeftHom (M a) (M b) (W.pair a b).common)
        (W.pair a b).refinement.baseMap ≫
      pullback.fst (W.pair a b).common.firstProductModel.hom
        (canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).common.stage) ≫
      pullback.fst (M a).model.hom
        (Spec.map (CommRingCat.ofHom (W.pair a b).common.firstProductMap)) =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP a)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))))
        (hleft a b) ≫ (M a).originalMap := by
  refine (finitePair_whisker_comp_eq
    (W.schemeTransportedLeftOriginalMap D a b)
    (pullback.fst (W.schemePairLeftStageHom D a b) (W.schemePairToCommonBaseMap D a b))
    (W.pair a b).overlap.leftOriginalMap
    (W.schemeTransportedLeftOriginalMap_fst D a b)
    (pullback.fst (actualPairSchemeLeftHom (M a) (M b) (W.pair a b).common)
        (W.pair a b).refinement.baseMap ≫
      pullback.fst (W.pair a b).common.firstProductModel.hom
        (canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).common.stage) ≫
      pullback.fst (M a).model.hom
        (Spec.map (CommRingCat.ofHom (W.pair a b).common.firstProductMap)))).trans ?_
  dsimp only [ActualPairSchemeOverlap.leftOriginalMap,
    ActualPairRefinement.baseMap, ActualPairRefinement.identityIndex,
    ActualPairSchemeWitness.refinement]
  simp only [Category.assoc, actualLocalizedRefinedObjectMap, localizedTailPullbackMap,
    pullback.map, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  have hx := congrArg (fun f => f ≫ pullback.fst (M a).model.hom
      (Spec.map (CommRingCat.ofHom (W.pair a b).common.firstProductMap)))
    (actualPairOverLeftOriginalMap_fst (hleft a b) (M a) (M b) (W.pair a b).common)
  have hy := (W.pair a b).common.firstOriginalProductMap_fst (hleft a b)
  simpa only [Category.assoc, actualPairSchemeLeftHom] using! hx.trans hy

/-- The transported original source still projects to the original patch map,
not to a separately chosen comparison map. -/
theorem schemeTransportedRightOriginalMap_original (a b : P) :
    W.schemeTransportedRightOriginalMap D a b ≫
      pullback.fst (W.schemePairRightStageHom D a b) (W.schemePairToCommonBaseMap D a b) ≫
      pullback.fst (actualPairSchemeRightHom (M a) (M b) (W.pair a b).common)
        (W.pair a b).refinement.baseMap ≫
      pullback.fst (W.pair a b).common.secondProductModel.hom
        (canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).common.stage) ≫
      pullback.fst (M b).model.hom
        (Spec.map (CommRingCat.ofHom (W.pair a b).common.secondProductMap)) =
      SameOriginalPatch.restrictionMap A.toCommGroupSchemeOver (uPair a b) (uP b)
        (Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))))
        (hright a b) ≫ (M b).originalMap := by
  refine (finitePair_whisker_comp_eq
    (W.schemeTransportedRightOriginalMap D a b)
    (pullback.fst (W.schemePairRightStageHom D a b) (W.schemePairToCommonBaseMap D a b))
    (W.pair a b).overlap.rightOriginalMap
    (W.schemeTransportedRightOriginalMap_fst D a b)
    (pullback.fst (actualPairSchemeRightHom (M a) (M b) (W.pair a b).common)
        (W.pair a b).refinement.baseMap ≫
      pullback.fst (W.pair a b).common.secondProductModel.hom
        (canonicalLocalizedNormalizationMap R i (s a*s b) (W.pair a b).common.stage) ≫
      pullback.fst (M b).model.hom
        (Spec.map (CommRingCat.ofHom (W.pair a b).common.secondProductMap)))).trans ?_
  dsimp only [ActualPairSchemeOverlap.rightOriginalMap,
    ActualPairRefinement.baseMap, ActualPairRefinement.identityIndex,
    ActualPairSchemeWitness.refinement]
  simp only [Category.assoc, actualLocalizedRefinedObjectMap, localizedTailPullbackMap,
    pullback.map, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  have hx := congrArg (fun f => f ≫ pullback.fst (M b).model.hom
      (Spec.map (CommRingCat.ofHom (W.pair a b).common.secondProductMap)))
    (actualPairOverRightOriginalMap_fst (hright a b) (M a) (M b) (W.pair a b).common)
  have hy := (W.pair a b).common.secondOriginalProductMap_fst (hright a b)
  simpa only [Category.assoc, actualPairSchemeRightHom] using! hx.trans hy


end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
