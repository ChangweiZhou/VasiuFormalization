import RequestProject.Vasiu.WeierstrassCubicInputInfinityAffineRestriction
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout
import RequestProject.Vasiu.TwoOpenUnionGluing

/-! # Addition on the entire actual Y×Z input spectrum

Glue the existing affine-pair addition on D(v) with the new input-infinity
formula on D(E). Their actual intersection is Spec C[1/(vE)], and v,E
generate the unit ideal in the original Y×Z tensor ring C. Ellipticity is
used only by the existing complete affine-pair addition on D(v).

This is the complete mixed input chart, not yet the global projective square.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem inputInfinityDVE_isPushout :
    IsPushout
      (CommRingCat.ofHom (inputInfinityAffineMap W))
      (CommRingCat.ofHom (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)))
      (CommRingCat.ofHom (inputInfinityOverlapFromV W))
      (CommRingCat.ofHom (inputInfinityOverlapFromNew W)) :=
  chosenLocalizationAwayProduct_isPushout
    (R := InputInfinityPairRing W) (Sx := InputInfinityAffineRing W)
    (Sy := InputInfinityRing W) (P := InputInfinityOverlapRing W)
    (inputInfinityPairLeft W (affineV W)) (inputInfinityDenominator W)
    (inputInfinityOverlapFromV W) (inputInfinityOverlapFromNew W)
    (inputInfinityOverlapFromV_pair W) (inputInfinityOverlapFromNew_pair W)

/-- The named D(vE) object is the categorical intersection inside Spec C. -/
theorem inputInfinityDVE_isPullback :
    IsPullback (inputInfinityOverlapToV W) (inputInfinityOverlapToNew W)
      (inputInfinityAffineInclusion W) (inputInfinityNewInclusion W) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (inputInfinityDVE_isPushout W)

def inputInfinityUnionOpen : (Spec (CommRingCat.of (InputInfinityPairRing W))).Opens :=
  TwoOpenUnion.unionOpen (inputInfinityAffineInclusion W) (inputInfinityNewInclusion W)

/-- The two actual localizations cover the entire Y×Z spectrum. -/
theorem inputInfinityUnionOpen_eq_top : inputInfinityUnionOpen W = ⊤ := by
  have hc : (⨆ i : Fin 2, ((inputInfinityAffinePairCover W).f i).opensRange) = ⊤ :=
    (inputInfinityAffinePairCover W).openCover.iSup_opensRange
  apply top_unique
  rw [← hc]
  refine iSup_le fun i => ?_
  fin_cases i
  · change (inputInfinityAffineInclusion W).opensRange ≤
      (inputInfinityAffineInclusion W).opensRange ⊔ (inputInfinityNewInclusion W).opensRange
    exact le_sup_left
  · change (inputInfinityNewInclusion W).opensRange ≤
      (inputInfinityAffineInclusion W).opensRange ⊔ (inputInfinityNewInclusion W).opensRange
    exact le_sup_right

def inputInfinityWholeToUnion : Spec (CommRingCat.of (InputInfinityPairRing W)) ⟶
    (inputInfinityUnionOpen W).toScheme :=
  IsOpenImmersion.lift (inputInfinityUnionOpen W).ι
    (𝟙 (Spec (CommRingCat.of (InputInfinityPairRing W)))) (by
      rw [Scheme.Opens.range_ι, inputInfinityUnionOpen_eq_top]
      exact Set.subset_univ _)

@[reassoc (attr := simp)] theorem inputInfinityWholeToUnion_inclusion :
    inputInfinityWholeToUnion W ≫ (inputInfinityUnionOpen W).ι =
      𝟙 (Spec (CommRingCat.of (InputInfinityPairRing W))) :=
  IsOpenImmersion.lift_fac _ _ _

private theorem inputInfinityAffine_toUnion :
    inputInfinityAffineInclusion W ≫ inputInfinityWholeToUnion W =
      TwoOpenUnion.inl (inputInfinityAffineInclusion W) (inputInfinityNewInclusion W) := by
  apply (cancel_mono (inputInfinityUnionOpen W).ι).mp
  simp only [Category.assoc, inputInfinityWholeToUnion_inclusion, Category.comp_id]
  exact (TwoOpenUnion.inl_ι _ _).symm

private theorem inputInfinityNew_toUnion :
    inputInfinityNewInclusion W ≫ inputInfinityWholeToUnion W =
      TwoOpenUnion.inr (inputInfinityAffineInclusion W) (inputInfinityNewInclusion W) := by
  apply (cancel_mono (inputInfinityUnionOpen W).ι).mp
  simp only [Category.assoc, inputInfinityWholeToUnion_inclusion, Category.comp_id]
  exact (TwoOpenUnion.inr_ι _ _).symm

variable [W.IsElliptic]

def inputInfinityUnionSum : (inputInfinityUnionOpen W).toScheme ⟶ projectiveScheme W :=
  TwoOpenUnion.glue (inputInfinityAffineInclusion W) (inputInfinityNewInclusion W)
    (inputInfinityDVE_isPullback W) (inputInfinityAffineSum W) (inputInfinitySum W)
    (inputInfinityAffineSum_overlap W)

/-- Addition on every pair consisting of a Y-chart input and an affine input. -/
def inputInfinityPairSum : Spec (CommRingCat.of (InputInfinityPairRing W)) ⟶ projectiveScheme W :=
  inputInfinityWholeToUnion W ≫ inputInfinityUnionSum W

@[reassoc] theorem inputInfinityPairSum_affine :
    inputInfinityAffineInclusion W ≫ inputInfinityPairSum W = inputInfinityAffineSum W := by
  rw [inputInfinityPairSum, ← Category.assoc, inputInfinityAffine_toUnion]
  exact TwoOpenUnion.inl_glue _ _ _ _ _ _

@[reassoc] theorem inputInfinityPairSum_new :
    inputInfinityNewInclusion W ≫ inputInfinityPairSum W = inputInfinitySum W := by
  rw [inputInfinityPairSum, ← Category.assoc, inputInfinityNew_toUnion]
  exact TwoOpenUnion.inr_glue _ _ _ _ _ _

@[reassoc] theorem inputInfinityUnionSum_over :
    inputInfinityUnionSum W ≫ structureMorphism W =
      (inputInfinityUnionOpen W).ι ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (InputInfinityPairRing W))) :=
  TwoOpenUnion.glue_over _ _ _ _ _ _ (structureMorphism W)
    (Spec.map (CommRingCat.ofHom (algebraMap A (InputInfinityPairRing W))))
    (inputInfinityAffineSum_over W) (inputInfinityNewSum_over W)

/-- The entire mixed-input addition retains the original coefficient map. -/
@[reassoc] theorem inputInfinityPairSum_over :
    inputInfinityPairSum W ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (algebraMap A (InputInfinityPairRing W))) := by
  simp only [inputInfinityPairSum, Category.assoc, inputInfinityUnionSum_over,
    inputInfinityWholeToUnion_inclusion_assoc, Category.id_comp]

theorem inputInfinityPairSum_unique
    (f : Spec (CommRingCat.of (InputInfinityPairRing W)) ⟶ projectiveScheme W)
    (hv : inputInfinityAffineInclusion W ≫ f = inputInfinityAffineSum W)
    (he : inputInfinityNewInclusion W ≫ f = inputInfinitySum W) : f = inputInfinityPairSum W := by
  apply (inputInfinityAffinePairCover W).openCover.hom_ext
  intro i
  change Fin 2 at i
  fin_cases i
  · change inputInfinityAffineInclusion W ≫ f =
      inputInfinityAffineInclusion W ≫ inputInfinityPairSum W
    exact hv.trans (inputInfinityPairSum_affine W).symm
  · change inputInfinityNewInclusion W ≫ f =
      inputInfinityNewInclusion W ≫ inputInfinityPairSum W
    exact he.trans (inputInfinityPairSum_new W).symm

end VasiuICM.WeierstrassCubic
