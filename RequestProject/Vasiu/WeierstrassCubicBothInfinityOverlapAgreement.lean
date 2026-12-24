import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapCross
import RequestProject.Vasiu.WeierstrassCubicAffineSumComparison

/-! # Agreement with the complete Y×Z addition on the actual D(t) overlap

The actual mixed-input two-open cover is pulled back by its explicit tensor
map. On D(E), normalized Y/Z comparison uses the checked mixed cross minors.
On D(v), the checked affine-sum adapter uses both secant and tangent minors.
No density, reducedness, cancellation by an input difference, or assumed
scheme-map compatibility occurs in this descent.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def bothInfinitySecondV : BothInfinitySecondAffineRing W := bothInfinitySecondAffineInput W 1

def bothInfinitySecondE : BothInfinitySecondAffineRing W :=
  bothInfinitySecondAffineToMixed W (inputInfinityDenominator W)

abbrev BothInfinitySecondVRing := Localization.Away (bothInfinitySecondV W)
abbrev BothInfinitySecondERing := Localization.Away (bothInfinitySecondE W)

-- Dec 2 Mathlib: `CommRing` and `CommMonoid` read off one instance, so the kernel does not
-- compare two copies of the nested-localization monoid structure.
instance bothInfinitySecondVRing_commRing : CommRing (BothInfinitySecondVRing W) :=
  @OreLocalization.instCommRing (BothInfinitySecondAffineRing W) (bothInfinitySecondAffineRing_commRing W)
    (Submonoid.powers (bothInfinitySecondV W)) (OreLocalization.oreSetComm _)
instance (priority := high) bothInfinitySecondVRing_commMonoid : CommMonoid (BothInfinitySecondVRing W) :=
  @CommRing.toCommMonoid _ (bothInfinitySecondVRing_commRing W)
instance (priority := high) bothInfinitySecondVRing_ring : Ring (BothInfinitySecondVRing W) :=
  @CommRing.toRing _ (bothInfinitySecondVRing_commRing W)
instance (priority := high) bothInfinitySecondVRing_commSemiring : CommSemiring (BothInfinitySecondVRing W) :=
  @CommRing.toCommSemiring _ (bothInfinitySecondVRing_commRing W)
instance (priority := high) bothInfinitySecondVRing_semiring : Semiring (BothInfinitySecondVRing W) :=
  @CommSemiring.toSemiring _ (bothInfinitySecondVRing_commSemiring W)
instance bothInfinitySecondERing_commRing : CommRing (BothInfinitySecondERing W) :=
  @OreLocalization.instCommRing (BothInfinitySecondAffineRing W) (bothInfinitySecondAffineRing_commRing W)
    (Submonoid.powers (bothInfinitySecondE W)) (OreLocalization.oreSetComm _)
instance (priority := high) bothInfinitySecondERing_commMonoid : CommMonoid (BothInfinitySecondERing W) :=
  @CommRing.toCommMonoid _ (bothInfinitySecondERing_commRing W)
instance (priority := high) bothInfinitySecondERing_ring : Ring (BothInfinitySecondERing W) :=
  @CommRing.toRing _ (bothInfinitySecondERing_commRing W)
instance (priority := high) bothInfinitySecondERing_commSemiring : CommSemiring (BothInfinitySecondERing W) :=
  @CommRing.toCommSemiring _ (bothInfinitySecondERing_commRing W)
instance (priority := high) bothInfinitySecondERing_semiring : Semiring (BothInfinitySecondERing W) :=
  @CommSemiring.toSemiring _ (bothInfinitySecondERing_commSemiring W)

-- Mathlib v4.34: the private `CommRing` shortcut instance `bothInfinitySecondVRing_commRing` on this abbreviation never
-- finishes elaborating; the instance is found through `Localization.Away` directly.

-- Mathlib v4.34: the private `CommRing` shortcut instance `bothInfinitySecondERing_commRing` on this abbreviation never
-- finishes elaborating; the instance is found through `Localization.Away` directly.

def bothInfinitySecondVMap : BothInfinitySecondAffineRing W →+* BothInfinitySecondVRing W := algebraMap _ _
def bothInfinitySecondEMap : BothInfinitySecondAffineRing W →+* BothInfinitySecondERing W := algebraMap _ _

private theorem bothInfinitySecondV_unit :
    IsUnit (((bothInfinitySecondVMap W).comp (bothInfinitySecondAffineToMixed W))
      (inputInfinityPairLeft W (affineV W))) := by
  rw [RingHom.comp_apply,bothInfinitySecondAffineToMixed_left]
  exact IsLocalization.Away.algebraMap_isUnit (S := BothInfinitySecondVRing W)
    (bothInfinitySecondV W)

private theorem bothInfinitySecondE_unit :
    IsUnit (((bothInfinitySecondEMap W).comp (bothInfinitySecondAffineToMixed W))
      (inputInfinityDenominator W)) :=
  IsLocalization.Away.algebraMap_isUnit (S := BothInfinitySecondERing W) (bothInfinitySecondE W)

/-- Actual map from the old affine-input locus, over the same Y×Z tensor ring. -/
def bothInfinitySecondVFromAffine : InputInfinityAffineRing W →+* BothInfinitySecondVRing W :=
  Localization.awayLift ((bothInfinitySecondVMap W).comp (bothInfinitySecondAffineToMixed W))
    (inputInfinityPairLeft W (affineV W)) (bothInfinitySecondV_unit W)

/-- Actual map from the new mixed-input addition locus, over the same tensor ring. -/
def bothInfinitySecondEFromNew : InputInfinityRing W →+* BothInfinitySecondERing W :=
  Localization.awayLift ((bothInfinitySecondEMap W).comp (bothInfinitySecondAffineToMixed W))
    (inputInfinityDenominator W) (bothInfinitySecondE_unit W)

@[simp] theorem bothInfinitySecondVFromAffine_pair (r : InputInfinityPairRing W) :
    bothInfinitySecondVFromAffine W (inputInfinityAffineMap W r) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineToMixed W r) :=
  IsLocalization.Away.lift_eq _ (bothInfinitySecondV_unit W) r

@[simp] theorem bothInfinitySecondEFromNew_pair (r : InputInfinityPairRing W) :
    bothInfinitySecondEFromNew W
        (algebraMap (InputInfinityPairRing W) (InputInfinityRing W) r) =
      bothInfinitySecondEMap W (bothInfinitySecondAffineToMixed W r) :=
  IsLocalization.Away.lift_eq _ (bothInfinitySecondE_unit W) r

@[simp] theorem bothInfinitySecondVFromAffine_U :
    bothInfinitySecondVFromAffine W (inputInfinityAffineU W) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineInput W 0) := by
  change bothInfinitySecondVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairLeft W (affineU W))) = _
  rw [bothInfinitySecondVFromAffine_pair,bothInfinitySecondAffineToMixed_left]
  rfl

@[simp] theorem bothInfinitySecondVFromAffine_V :
    bothInfinitySecondVFromAffine W (inputInfinityAffineV W) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineInput W 1) := by
  change bothInfinitySecondVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairLeft W (affineV W))) = _
  rw [bothInfinitySecondVFromAffine_pair,bothInfinitySecondAffineToMixed_left]
  rfl

def bothInfinitySecondVInv : BothInfinitySecondVRing W :=
  bothInfinitySecondVFromAffine W (inputInfinityAffineInv W)

theorem bothInfinitySecondVInv_spec :
    bothInfinitySecondVMap W (bothInfinitySecondAffineInput W 1)*bothInfinitySecondVInv W = 1 := by
  simpa only [RingHom.map_mul,RingHom.map_one,bothInfinitySecondVFromAffine_V] using!
    congrArg (bothInfinitySecondVFromAffine W) (inputInfinityAffineInv_spec W)

def bothInfinitySecondVAffinePair : SecantPairRing W →+* BothInfinitySecondVRing W :=
  (bothInfinitySecondVFromAffine W).comp (inputInfinityAffinePair W)

@[simp] theorem bothInfinitySecondVAffinePair_base (a : A) :
    bothInfinitySecondVAffinePair W (algebraMap A (SecantPairRing W) a) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineBase W a) := by
  rw [bothInfinitySecondVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_base]
  change bothInfinitySecondVFromAffine W
    (inputInfinityAffineMap W (algebraMap A (InputInfinityPairRing W) a)) = _
  rw [bothInfinitySecondVFromAffine_pair,bothInfinitySecondAffineToMixed_base]

@[simp] theorem bothInfinitySecondVAffinePair_X₁ :
    bothInfinitySecondVAffinePair W (tangentPairLeft W (affineX W)) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineInput W 0)*bothInfinitySecondVInv W := by
  simp only [bothInfinitySecondVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_left,
    inputInfinityAffineFirst_X,RingHom.map_mul,bothInfinitySecondVFromAffine_U]
  rfl

@[simp] theorem bothInfinitySecondVAffinePair_Y₁ :
    bothInfinitySecondVAffinePair W (tangentPairLeft W (affineY W)) = bothInfinitySecondVInv W := by
  simp only [bothInfinitySecondVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_left,
    inputInfinityAffineFirst_Y]
  rfl

@[simp] theorem bothInfinitySecondVAffinePair_X₂ :
    bothInfinitySecondVAffinePair W (tangentPairRight W (affineX W)) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineInput W 2)*
        bothInfinitySecondVMap W (bothInfinitySecondAffineInvT W) := by
  simp only [bothInfinitySecondVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_right]
  change bothInfinitySecondVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairRight W (affineX W))) = _
  rw [bothInfinitySecondVFromAffine_pair,bothInfinitySecondAffineToMixed_right,
    bothInfinitySecondAffineSecond_X,RingHom.map_mul]

@[simp] theorem bothInfinitySecondVAffinePair_Y₂ :
    bothInfinitySecondVAffinePair W (tangentPairRight W (affineY W)) =
      bothInfinitySecondVMap W (bothInfinitySecondAffineInvT W) := by
  simp only [bothInfinitySecondVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_right]
  change bothInfinitySecondVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairRight W (affineY W))) = _
  rw [bothInfinitySecondVFromAffine_pair,bothInfinitySecondAffineToMixed_right,
    bothInfinitySecondAffineSecond_Y]

/-- The original new-chart output on the actual second-affine overlap. -/
def bothInfinitySecondNewSum : bothInfinitySecondAffineScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (bothInfinitySecondAffineOutput W)) ≫ inputYChartInclusion W

@[reassoc] theorem bothInfinitySecondNewSum_eq :
    bothInfinitySecondAffineInclusion W ≫ bothInfinitySum W = bothInfinitySecondNewSum W := by
  simp only [bothInfinitySecondAffineInclusion,bothInfinitySum,bothInfinitySecondNewSum,
    ← Category.assoc,← Spec.map_comp]
  rfl

private theorem bothInfinitySecondV_affine_compare [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom (bothInfinitySecondVAffinePair W)) ≫ affinePairSum W =
      Spec.map (CommRingCat.ofHom ((bothInfinitySecondVMap W).comp
        (bothInfinitySecondAffineOutput W))) ≫ inputYChartInclusion W := by
  apply affinePairSum_compare_Y (R := BothInfinitySecondVRing W) W (bothInfinitySecondVAffinePair W)
    ((bothInfinitySecondVMap W).comp (bothInfinitySecondAffineOutput W))
  · intro a
    simp only [RingHom.comp_apply,bothInfinitySecondAffineOutput_base,bothInfinitySecondVAffinePair_base]
  · intro b i j
    exact bothInfinitySecondAffine_affine_normalized_cross W
      (bothInfinitySecondVMap W) (bothInfinitySecondVAffinePair W) (bothInfinitySecondVInv W)
      (bothInfinitySecondVAffinePair_base W) (bothInfinitySecondVAffinePair_X₁ W)
      (bothInfinitySecondVAffinePair_Y₁ W) (bothInfinitySecondVAffinePair_X₂ W)
      (bothInfinitySecondVAffinePair_Y₂ W) (bothInfinitySecondVInv_spec W) b i j

def bothInfinitySecondEInv : BothInfinitySecondERing W :=
  bothInfinitySecondEFromNew W (inputInfinityInverse W)

def bothInfinitySecondECoordinates (i : Fin 3) : BothInfinitySecondERing W :=
  bothInfinitySecondEMap W (bothInfinitySecondAffineToMixed W (inputInfinityCoordinates W i))

theorem bothInfinitySecondEInv_spec :
    bothInfinitySecondECoordinates W 2*bothInfinitySecondEInv W = 1 := by
  have h := congrArg (bothInfinitySecondEFromNew W)
    (IsLocalization.Away.mul_invSelf (S := InputInfinityRing W) (inputInfinityDenominator W))
  simp only [RingHom.map_mul,RingHom.map_one,bothInfinitySecondEFromNew_pair] at h
  exact h

def bothInfinitySecondEOldOutput : AffineCoordinateRing W →+* BothInfinitySecondERing W :=
  (bothInfinitySecondEFromNew W).comp (inputInfinitySumRingHom W)

@[simp] theorem bothInfinitySecondEOldOutput_base (a : A) :
    bothInfinitySecondEOldOutput W (algebraMap A (AffineCoordinateRing W) a) =
      bothInfinitySecondEMap W (bothInfinitySecondAffineBase W a) := by
  rw [bothInfinitySecondEOldOutput,RingHom.comp_apply,inputInfinitySumRingHom_base]
  change bothInfinitySecondEFromNew W
    (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
      (algebraMap A (InputInfinityPairRing W) a)) = _
  rw [bothInfinitySecondEFromNew_pair,bothInfinitySecondAffineToMixed_base]

@[simp] theorem bothInfinitySecondEOldOutput_X :
    bothInfinitySecondEOldOutput W (affineX W) =
      bothInfinitySecondECoordinates W 0*bothInfinitySecondEInv W := by
  simp only [bothInfinitySecondEOldOutput,RingHom.comp_apply,inputInfinitySumRingHom_X,
    inputInfinitySumX,RingHom.map_mul,bothInfinitySecondEFromNew_pair]
  rfl

@[simp] theorem bothInfinitySecondEOldOutput_Y :
    bothInfinitySecondEOldOutput W (affineY W) =
      bothInfinitySecondECoordinates W 1*bothInfinitySecondEInv W := by
  simp only [bothInfinitySecondEOldOutput,RingHom.comp_apply,inputInfinitySumRingHom_Y,
    inputInfinitySumY,RingHom.map_mul,bothInfinitySecondEFromNew_pair]
  rfl

private theorem bothInfinitySecondE_new_compare :
    Spec.map (CommRingCat.ofHom ((bothInfinitySecondEMap W).comp
        (bothInfinitySecondAffineOutput W))) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (bothInfinitySecondEOldOutput W)) ≫ affineChartInclusion W := by
  apply normalizedYZ_compare (R := BothInfinitySecondERing W) W
    (fun i => bothInfinitySecondEMap W (bothInfinitySecondAffineCoordinates W i))
    (bothInfinitySecondECoordinates W)
    (bothInfinitySecondEMap W (bothInfinitySecondAffineYInv W)) (bothInfinitySecondEInv W)
    (bothInfinitySecondAffine_mappedYInv W (bothInfinitySecondEMap W))
    (bothInfinitySecondEInv_spec W)
    (bothInfinitySecondAffine_mixed_cross W (bothInfinitySecondEMap W))
    ((bothInfinitySecondEMap W).comp (bothInfinitySecondAffineOutput W))
    (bothInfinitySecondEOldOutput W)
  · intro a
    simp only [RingHom.comp_apply,bothInfinitySecondAffineOutput_base,bothInfinitySecondEOldOutput_base]
  · simp only [RingHom.comp_apply,bothInfinitySecondAffineOutput_U,RingHom.map_mul]
  · simp only [RingHom.comp_apply,bothInfinitySecondAffineOutput_V,RingHom.map_mul]
  · exact bothInfinitySecondEOldOutput_X W
  · exact bothInfinitySecondEOldOutput_Y W

def bothInfinitySecondOldSum [W.IsElliptic] : bothInfinitySecondAffineScheme W ⟶ projectiveScheme W :=
  bothInfinitySecondAffineToMixedScheme W ≫ inputInfinityPairSum W

private theorem bothInfinitySecondV_agreement [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom (bothInfinitySecondVMap W)) ≫ bothInfinitySecondNewSum W =
      Spec.map (CommRingCat.ofHom (bothInfinitySecondVMap W)) ≫ bothInfinitySecondOldSum W := by
  have hpair : (bothInfinitySecondVFromAffine W).comp (inputInfinityAffineMap W) =
      (bothInfinitySecondVMap W).comp (bothInfinitySecondAffineToMixed W) :=
    RingHom.ext (bothInfinitySecondVFromAffine_pair W)
  calc
    _ = Spec.map (CommRingCat.ofHom ((bothInfinitySecondVMap W).comp
        (bothInfinitySecondAffineOutput W))) ≫ inputYChartInclusion W := by
      simp only [bothInfinitySecondNewSum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinitySecondVAffinePair W)) ≫ affinePairSum W :=
      (bothInfinitySecondV_affine_compare W).symm
    _ = Spec.map (CommRingCat.ofHom (bothInfinitySecondVFromAffine W)) ≫ inputInfinityAffineSum W := by
      simp only [inputInfinityAffineSum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinitySecondVFromAffine W)) ≫
        inputInfinityAffineInclusion W ≫ inputInfinityPairSum W := by
      rw [inputInfinityPairSum_affine]
    _ = _ := by
      simp only [bothInfinitySecondOldSum,bothInfinitySecondAffineToMixedScheme,
        inputInfinityAffineInclusion,← Category.assoc,← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((bothInfinitySecondVFromAffine W).comp
          (inputInfinityAffineMap W))) ≫ inputInfinityPairSum W = _
      rw [hpair]
      rfl

private theorem bothInfinitySecondE_agreement [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom (bothInfinitySecondEMap W)) ≫ bothInfinitySecondNewSum W =
      Spec.map (CommRingCat.ofHom (bothInfinitySecondEMap W)) ≫ bothInfinitySecondOldSum W := by
  have hpair : (bothInfinitySecondEFromNew W).comp
      (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)) =
      (bothInfinitySecondEMap W).comp (bothInfinitySecondAffineToMixed W) :=
    RingHom.ext (bothInfinitySecondEFromNew_pair W)
  calc
    _ = Spec.map (CommRingCat.ofHom ((bothInfinitySecondEMap W).comp
        (bothInfinitySecondAffineOutput W))) ≫ inputYChartInclusion W := by
      simp only [bothInfinitySecondNewSum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinitySecondEOldOutput W)) ≫ affineChartInclusion W :=
      bothInfinitySecondE_new_compare W
    _ = Spec.map (CommRingCat.ofHom (bothInfinitySecondEFromNew W)) ≫ inputInfinitySum W := by
      simp only [inputInfinitySum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinitySecondEFromNew W)) ≫
        inputInfinityNewInclusion W ≫ inputInfinityPairSum W := by
      rw [inputInfinityPairSum_new]
    _ = _ := by
      simp only [bothInfinitySecondOldSum,bothInfinitySecondAffineToMixedScheme,
        inputInfinityNewInclusion,← Category.assoc,← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((bothInfinitySecondEFromNew W).comp
          (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)))) ≫ inputInfinityPairSum W = _
      rw [hpair]
      rfl

theorem bothInfinitySecondCover_span :
    Ideal.span ({bothInfinitySecondV W,bothInfinitySecondE W} : Set (BothInfinitySecondAffineRing W)) = ⊤ := by
  have h := congrArg (Ideal.map (bothInfinitySecondAffineToMixed W))
    (inputInfinityCoverGenerators_span_eq_top W)
  simpa only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.map_top,
    bothInfinitySecondAffineToMixed_left] using! h

def bothInfinitySecondCoverGenerators : Fin 2 → BothInfinitySecondAffineRing W :=
  ![bothInfinitySecondV W,bothInfinitySecondE W]

theorem bothInfinitySecondCover_span_range :
    Ideal.span (Set.range (bothInfinitySecondCoverGenerators W)) = ⊤ := by
  simpa only [bothInfinitySecondCoverGenerators,Matrix.range_cons,Matrix.range_empty,
    Set.union_empty,Set.singleton_union] using bothInfinitySecondCover_span W

def bothInfinitySecondOpenCover : (Spec (CommRingCat.of (BothInfinitySecondAffineRing W))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of (BothInfinitySecondAffineRing W))
    (bothInfinitySecondCoverGenerators W) (bothInfinitySecondCover_span_range W)

/-- Agreement with the checked complete Y×Z sum on the entire actual D(t) overlap. -/
theorem bothInfinitySecondAffine_sum [W.IsElliptic] :
    bothInfinitySecondAffineInclusion W ≫ bothInfinitySum W =
      bothInfinitySecondAffineToMixedScheme W ≫ inputInfinityPairSum W := by
  rw [bothInfinitySecondNewSum_eq]
  change bothInfinitySecondNewSum W = bothInfinitySecondOldSum W
  apply (bothInfinitySecondOpenCover W).openCover.hom_ext
  intro i
  change Fin 2 at i
  fin_cases i
  · exact bothInfinitySecondV_agreement W
  · exact bothInfinitySecondE_agreement W

end VasiuICM.WeierstrassCubic
