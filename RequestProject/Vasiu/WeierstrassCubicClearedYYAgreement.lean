import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities
import RequestProject.Vasiu.WeierstrassCubicClearedYCharts
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # Agreement of the actual cleared secant and tangent Y maps

The chosen simultaneous localization is the actual intersection of the two
Y opens. The cross minors imply equality of the normalized coordinates there,
and quotient extensionality then proves equality of the actual morphisms to
the original projective cubic. No geometric nondegeneracy or coverage is used.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart

universe u

section ProductLocalization

variable {B : Type u} [CommRing B]

private abbrev clearedYYProductRing (x y : B) := Localization.Away (x * y)

private def clearedYYProductFromLeft (x y : B) :
    Localization.Away x →+* clearedYYProductRing x y :=
  IsLocalization.Away.awayToAwayRight
    (S := Localization.Away x) (P := clearedYYProductRing x y) x y

private def clearedYYProductFromRight (x y : B) :
    Localization.Away y →+* clearedYYProductRing x y :=
  IsLocalization.Away.awayToAwayLeft
    (S := Localization.Away y) (P := clearedYYProductRing x y) y x

private theorem clearedYYProductFromLeft_pair (x y a : B) :
    clearedYYProductFromLeft x y (algebraMap B (Localization.Away x) a) =
      algebraMap B (clearedYYProductRing x y) a :=
  IsLocalization.Away.awayToAwayRight_eq x y a

private theorem clearedYYProductFromRight_pair (x y a : B) :
    clearedYYProductFromRight x y (algebraMap B (Localization.Away y) a) =
      algebraMap B (clearedYYProductRing x y) a :=
  IsLocalization.Away.awayToAwayLeft_eq y x a

private theorem clearedYYProductFromLeft_inv (x y : B) :
    algebraMap B (clearedYYProductRing x y) x *
        clearedYYProductFromLeft x y
          (IsLocalization.Away.invSelf (S := Localization.Away x) x) = 1 := by
  have h := congrArg (clearedYYProductFromLeft x y)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
  simpa only [map_mul, map_one, clearedYYProductFromLeft_pair] using! h

private theorem clearedYYProductFromRight_inv (x y : B) :
    algebraMap B (clearedYYProductRing x y) y *
        clearedYYProductFromRight x y
          (IsLocalization.Away.invSelf (S := Localization.Away y) y) = 1 := by
  have h := congrArg (clearedYYProductFromRight x y)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away y) y)
  simpa only [map_mul, map_one, clearedYYProductFromRight_pair] using! h

private theorem clearedYYProduct_normalized
    (P Q : Fin 3 → B) (i : Fin 3) (h : P i * Q 1 = P 1 * Q i) :
    clearedYYProductFromLeft (P 1) (Q 1)
        (algebraMap B (Localization.Away (P 1)) (P i) *
          IsLocalization.Away.invSelf (S := Localization.Away (P 1)) (P 1)) =
      clearedYYProductFromRight (P 1) (Q 1)
        (algebraMap B (Localization.Away (Q 1)) (Q i) *
          IsLocalization.Away.invSelf (S := Localization.Away (Q 1)) (Q 1)) := by
  simp only [map_mul, clearedYYProductFromLeft_pair, clearedYYProductFromRight_pair]
  apply clearedCross_normalize
  · simpa only [map_mul] using!
      congrArg (algebraMap B (clearedYYProductRing (P 1) (Q 1))) h
  · exact clearedYYProductFromLeft_inv (P 1) (Q 1)
  · exact clearedYYProductFromRight_inv (P 1) (Q 1)

private theorem clearedYYProduct_isPushout (x y : B) :
    IsPushout
      (CommRingCat.ofHom (algebraMap B (Localization.Away x)))
      (CommRingCat.ofHom (algebraMap B (Localization.Away y)))
      (CommRingCat.ofHom (clearedYYProductFromLeft x y))
      (CommRingCat.ofHom (clearedYYProductFromRight x y)) :=
  chosenLocalizationAwayProduct_isPushout
    (R := B) (Sx := Localization.Away x) (Sy := Localization.Away y)
    (P := clearedYYProductRing x y) x y
    (clearedYYProductFromLeft x y) (clearedYYProductFromRight x y)
    (clearedYYProductFromLeft_pair x y) (clearedYYProductFromRight_pair x y)

end ProductLocalization

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Simultaneously invert the actual secant and tangent Y coordinates. -/
abbrev ClearedSecantTangentYYOverlapRing :=
  Localization.Away (clearedSecantCoordinates W 1 * clearedTangentCoordinates W 1)

def clearedSecantTangentYYOverlapFromSecant :
    ClearedSecantYRing W →+* ClearedSecantTangentYYOverlapRing W :=
  clearedYYProductFromLeft (clearedSecantCoordinates W 1) (clearedTangentCoordinates W 1)

def clearedSecantTangentYYOverlapFromTangent :
    ClearedTangentYRing W →+* ClearedSecantTangentYYOverlapRing W :=
  clearedYYProductFromRight (clearedSecantCoordinates W 1) (clearedTangentCoordinates W 1)

theorem clearedSecantTangentYYOverlapFromSecant_pair (r : SecantPairRing W) :
    clearedSecantTangentYYOverlapFromSecant W
        (algebraMap (SecantPairRing W) (ClearedSecantYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantTangentYYOverlapRing W) r :=
  clearedYYProductFromLeft_pair
    (clearedSecantCoordinates W 1) (clearedTangentCoordinates W 1) r

theorem clearedSecantTangentYYOverlapFromTangent_pair (r : SecantPairRing W) :
    clearedSecantTangentYYOverlapFromTangent W
        (algebraMap (SecantPairRing W) (ClearedTangentYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantTangentYYOverlapRing W) r :=
  clearedYYProductFromRight_pair
    (clearedSecantCoordinates W 1) (clearedTangentCoordinates W 1) r

/-- The actual X/Y coordinates agree on the simultaneous Y localization. -/
theorem clearedSecantTangentYYOverlap_U :
    clearedSecantTangentYYOverlapFromSecant W (clearedSecantYU W) =
      clearedSecantTangentYYOverlapFromTangent W (clearedTangentYU W) :=
  clearedYYProduct_normalized (clearedSecantCoordinates W) (clearedTangentCoordinates W)
    0 (clearedSecantTangent_cross W 0 1)

/-- The actual Z/Y coordinates agree on the simultaneous Y localization. -/
theorem clearedSecantTangentYYOverlap_V :
    clearedSecantTangentYYOverlapFromSecant W (clearedSecantYV W) =
      clearedSecantTangentYYOverlapFromTangent W (clearedTangentYV W) :=
  clearedYYProduct_normalized (clearedSecantCoordinates W) (clearedTangentCoordinates W)
    2 (clearedSecantTangent_cross W 2 1)

/-- Equality of the actual maps out of the original Y-affine quotient ring. -/
theorem clearedSecantTangentYYOverlap_sumRingHom :
    (clearedSecantTangentYYOverlapFromSecant W).comp (clearedSecantYRingHom W) =
      (clearedSecantTangentYYOverlapFromTangent W).comp (clearedTangentYRingHom W) := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change clearedSecantTangentYYOverlapFromSecant W
          (clearedSecantYRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) =
        clearedSecantTangentYYOverlapFromTangent W
          (clearedTangentYRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
      simp only [clearedSecantYRingHom_base, clearedTangentYRingHom_base,
        clearedSecantYBaseMap, clearedTangentYBaseMap, RingHom.comp_apply,
        clearedSecantTangentYYOverlapFromSecant_pair,
        clearedSecantTangentYYOverlapFromTangent_pair]
    · change clearedSecantTangentYYOverlapFromSecant W
          (clearedSecantYRingHom W (affineU W)) =
        clearedSecantTangentYYOverlapFromTangent W
          (clearedTangentYRingHom W (affineU W))
      rw [clearedSecantYRingHom_U, clearedTangentYRingHom_U]
      exact clearedSecantTangentYYOverlap_U W
  · change clearedSecantTangentYYOverlapFromSecant W
        (clearedSecantYRingHom W (affineV W)) =
      clearedSecantTangentYYOverlapFromTangent W
        (clearedTangentYRingHom W (affineV W))
    rw [clearedSecantYRingHom_V, clearedTangentYRingHom_V]
    exact clearedSecantTangentYYOverlap_V W

def clearedSecantTangentYYOverlapScheme : Scheme :=
  Spec (CommRingCat.of (ClearedSecantTangentYYOverlapRing W))

def clearedSecantTangentYYOverlapToSecant :
    clearedSecantTangentYYOverlapScheme W ⟶ clearedSecantYScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantTangentYYOverlapFromSecant W))

def clearedSecantTangentYYOverlapToTangent :
    clearedSecantTangentYYOverlapScheme W ⟶ clearedTangentYScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantTangentYYOverlapFromTangent W))

/-- Equality of the actual cleared secant and tangent morphisms to the cubic. -/
theorem clearedSecantTangentYYOverlap_sum :
    clearedSecantTangentYYOverlapToSecant W ≫ clearedSecantYSum W =
      clearedSecantTangentYYOverlapToTangent W ≫ clearedTangentYSum W := by
  simp only [clearedSecantTangentYYOverlapToSecant, clearedSecantTangentYYOverlapToTangent,
    clearedSecantYSum, clearedTangentYSum, ← Category.assoc, ← Spec.map_comp]
  simp only [Category.assoc]
  change Spec.map (CommRingCat.ofHom
      ((clearedSecantTangentYYOverlapFromSecant W).comp (clearedSecantYRingHom W))) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
    Spec.map (CommRingCat.ofHom
      ((clearedSecantTangentYYOverlapFromTangent W).comp (clearedTangentYRingHom W))) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι
  rw [clearedSecantTangentYYOverlap_sumRingHom]

/-- The named restrictions form the pushout of the two actual localizations. -/
theorem clearedSecantTangentYYOverlap_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedSecantYRing W)))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedTangentYRing W)))
      (CommRingCat.ofHom (clearedSecantTangentYYOverlapFromSecant W))
      (CommRingCat.ofHom (clearedSecantTangentYYOverlapFromTangent W)) :=
  clearedYYProduct_isPushout (clearedSecantCoordinates W 1) (clearedTangentCoordinates W 1)

/-- The chosen simultaneous localization is the actual affine intersection. -/
theorem clearedSecantTangentYYOverlap_isPullback_affine :
    IsPullback (clearedSecantTangentYYOverlapToSecant W)
      (clearedSecantTangentYYOverlapToTangent W)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (ClearedSecantYRing W))))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (ClearedTangentYRing W)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (clearedSecantTangentYYOverlap_isPushout W)

private def clearedYYAffinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance clearedYYAffinePairInclusion_isOpenImmersion :
    IsOpenImmersion (clearedYYAffinePairInclusion W) := by
  dsimp only [clearedYYAffinePairInclusion]
  infer_instance

private def clearedYYAffineSquareInclusion :
    Spec (CommRingCat.of (SecantPairRing W)) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
    clearedYYAffinePairInclusion W

private instance clearedYYAffineSquareInclusion_isOpenImmersion :
    IsOpenImmersion (clearedYYAffineSquareInclusion W) := by
  dsimp only [clearedYYAffineSquareInclusion]
  infer_instance

/-- The simultaneous Y localization is the intersection of the two named
cleared Y opens in the original cubic's relative square. -/
theorem clearedSecantTangentYYOverlap_isPullback :
    IsPullback (clearedSecantTangentYYOverlapToSecant W)
      (clearedSecantTangentYYOverlapToTangent W)
      (clearedSecantYOpenInclusion W) (clearedTangentYOpenInclusion W) := by
  have h := clearedSecantTangentYYOverlap_isPullback_affine W
  change IsPullback (clearedSecantTangentYYOverlapToSecant W)
    (clearedSecantTangentYYOverlapToTangent W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (ClearedSecantYRing W))) ≫
        clearedYYAffineSquareInclusion W)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (SecantPairRing W) (ClearedTangentYRing W))) ≫
        clearedYYAffineSquareInclusion W)
  exact IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _
      (clearedYYAffineSquareInclusion W) h.cone h.isLimit)

end VasiuICM.WeierstrassCubic
