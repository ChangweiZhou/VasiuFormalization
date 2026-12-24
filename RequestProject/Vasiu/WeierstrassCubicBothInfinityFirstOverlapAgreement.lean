import RequestProject.Vasiu.WeierstrassCubicBothInfinityFirstOverlapCross
import RequestProject.Vasiu.WeierstrassCubicAffineSumComparison

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! # Agreement with reversed Y×Z addition on the actual D(v) overlap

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

def bothInfinityFirstV : BothInfinityFirstAffineRing W := bothInfinityFirstAffineInput W 1

def bothInfinityFirstE : BothInfinityFirstAffineRing W :=
  bothInfinityFirstAffineToMixed W (inputInfinityDenominator W)

abbrev BothInfinityFirstVRing := Localization.Away (bothInfinityFirstV W)
abbrev BothInfinityFirstERing := Localization.Away (bothInfinityFirstE W)

-- Dec 2 Mathlib: `CommRing` and `CommMonoid` read off one instance, so the kernel does not
-- compare two copies of the nested-localization monoid structure.
instance bothInfinityFirstVRing_commRing : CommRing (BothInfinityFirstVRing W) :=
  @OreLocalization.instCommRing (BothInfinityFirstAffineRing W) (bothInfinityFirstAffineRing_commRing W)
    (Submonoid.powers (bothInfinityFirstV W)) (OreLocalization.oreSetComm _)
instance (priority := high) bothInfinityFirstVRing_commMonoid : CommMonoid (BothInfinityFirstVRing W) :=
  @CommRing.toCommMonoid _ (bothInfinityFirstVRing_commRing W)
instance (priority := high) bothInfinityFirstVRing_ring : Ring (BothInfinityFirstVRing W) :=
  @CommRing.toRing _ (bothInfinityFirstVRing_commRing W)
instance (priority := high) bothInfinityFirstVRing_commSemiring : CommSemiring (BothInfinityFirstVRing W) :=
  @CommRing.toCommSemiring _ (bothInfinityFirstVRing_commRing W)
instance (priority := high) bothInfinityFirstVRing_semiring : Semiring (BothInfinityFirstVRing W) :=
  @CommSemiring.toSemiring _ (bothInfinityFirstVRing_commSemiring W)
instance bothInfinityFirstERing_commRing : CommRing (BothInfinityFirstERing W) :=
  @OreLocalization.instCommRing (BothInfinityFirstAffineRing W) (bothInfinityFirstAffineRing_commRing W)
    (Submonoid.powers (bothInfinityFirstE W)) (OreLocalization.oreSetComm _)
instance (priority := high) bothInfinityFirstERing_commMonoid : CommMonoid (BothInfinityFirstERing W) :=
  @CommRing.toCommMonoid _ (bothInfinityFirstERing_commRing W)
instance (priority := high) bothInfinityFirstERing_ring : Ring (BothInfinityFirstERing W) :=
  @CommRing.toRing _ (bothInfinityFirstERing_commRing W)
instance (priority := high) bothInfinityFirstERing_commSemiring : CommSemiring (BothInfinityFirstERing W) :=
  @CommRing.toCommSemiring _ (bothInfinityFirstERing_commRing W)
instance (priority := high) bothInfinityFirstERing_semiring : Semiring (BothInfinityFirstERing W) :=
  @CommSemiring.toSemiring _ (bothInfinityFirstERing_commSemiring W)

-- Mathlib v4.34: the private `CommRing` shortcut instance `bothInfinityFirstVRing_commRing` on this abbreviation never
-- finishes elaborating; the instance is found through `Localization.Away` directly.

-- Mathlib v4.34: the private `CommRing` shortcut instance `bothInfinityFirstERing_commRing` on this abbreviation never
-- finishes elaborating; the instance is found through `Localization.Away` directly.

def bothInfinityFirstVMap : BothInfinityFirstAffineRing W →+* BothInfinityFirstVRing W := algebraMap _ _
def bothInfinityFirstEMap : BothInfinityFirstAffineRing W →+* BothInfinityFirstERing W := algebraMap _ _

private theorem bothInfinityFirstV_unit :
    IsUnit (((bothInfinityFirstVMap W).comp (bothInfinityFirstAffineToMixed W))
      (inputInfinityPairLeft W (affineV W))) := by
  rw [RingHom.comp_apply,bothInfinityFirstAffineToMixed_left]
  exact IsLocalization.Away.algebraMap_isUnit (S := BothInfinityFirstVRing W)
    (bothInfinityFirstV W)

private theorem bothInfinityFirstE_unit :
    IsUnit (((bothInfinityFirstEMap W).comp (bothInfinityFirstAffineToMixed W))
      (inputInfinityDenominator W)) :=
  IsLocalization.Away.algebraMap_isUnit (S := BothInfinityFirstERing W) (bothInfinityFirstE W)

/-- Actual map from the old affine-input locus, over the same Y×Z tensor ring. -/
def bothInfinityFirstVFromAffine : InputInfinityAffineRing W →+* BothInfinityFirstVRing W :=
  Localization.awayLift ((bothInfinityFirstVMap W).comp (bothInfinityFirstAffineToMixed W))
    (inputInfinityPairLeft W (affineV W)) (bothInfinityFirstV_unit W)

/-- Actual map from the new mixed-input addition locus, over the same tensor ring. -/
def bothInfinityFirstEFromNew : InputInfinityRing W →+* BothInfinityFirstERing W :=
  Localization.awayLift ((bothInfinityFirstEMap W).comp (bothInfinityFirstAffineToMixed W))
    (inputInfinityDenominator W) (bothInfinityFirstE_unit W)

@[simp] theorem bothInfinityFirstVFromAffine_pair (r : InputInfinityPairRing W) :
    bothInfinityFirstVFromAffine W (inputInfinityAffineMap W r) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineToMixed W r) :=
  IsLocalization.Away.lift_eq _ (bothInfinityFirstV_unit W) r

@[simp] theorem bothInfinityFirstEFromNew_pair (r : InputInfinityPairRing W) :
    bothInfinityFirstEFromNew W
        (algebraMap (InputInfinityPairRing W) (InputInfinityRing W) r) =
      bothInfinityFirstEMap W (bothInfinityFirstAffineToMixed W r) :=
  IsLocalization.Away.lift_eq _ (bothInfinityFirstE_unit W) r

@[simp] theorem bothInfinityFirstVFromAffine_U :
    bothInfinityFirstVFromAffine W (inputInfinityAffineU W) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineInput W 0) := by
  change bothInfinityFirstVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairLeft W (affineU W))) = _
  rw [bothInfinityFirstVFromAffine_pair,bothInfinityFirstAffineToMixed_left]
  rfl

@[simp] theorem bothInfinityFirstVFromAffine_V :
    bothInfinityFirstVFromAffine W (inputInfinityAffineV W) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineInput W 1) := by
  change bothInfinityFirstVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairLeft W (affineV W))) = _
  rw [bothInfinityFirstVFromAffine_pair,bothInfinityFirstAffineToMixed_left]
  rfl

def bothInfinityFirstVInv : BothInfinityFirstVRing W :=
  bothInfinityFirstVFromAffine W (inputInfinityAffineInv W)

theorem bothInfinityFirstVInv_spec :
    bothInfinityFirstVMap W (bothInfinityFirstAffineInput W 1)*bothInfinityFirstVInv W = 1 := by
  simpa only [RingHom.map_mul,RingHom.map_one,bothInfinityFirstVFromAffine_V] using!
    congrArg (bothInfinityFirstVFromAffine W) (inputInfinityAffineInv_spec W)

def bothInfinityFirstVAffinePair : SecantPairRing W →+* BothInfinityFirstVRing W :=
  (bothInfinityFirstVFromAffine W).comp (inputInfinityAffinePair W)

@[simp] theorem bothInfinityFirstVAffinePair_base (a : A) :
    bothInfinityFirstVAffinePair W (algebraMap A (SecantPairRing W) a) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineBase W a) := by
  rw [bothInfinityFirstVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_base]
  change bothInfinityFirstVFromAffine W
    (inputInfinityAffineMap W (algebraMap A (InputInfinityPairRing W) a)) = _
  rw [bothInfinityFirstVFromAffine_pair,bothInfinityFirstAffineToMixed_base]

@[simp] theorem bothInfinityFirstVAffinePair_X₁ :
    bothInfinityFirstVAffinePair W (tangentPairLeft W (affineX W)) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineInput W 0)*bothInfinityFirstVInv W := by
  simp only [bothInfinityFirstVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_left,
    inputInfinityAffineFirst_X,RingHom.map_mul,bothInfinityFirstVFromAffine_U]
  rfl

@[simp] theorem bothInfinityFirstVAffinePair_Y₁ :
    bothInfinityFirstVAffinePair W (tangentPairLeft W (affineY W)) = bothInfinityFirstVInv W := by
  simp only [bothInfinityFirstVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_left,
    inputInfinityAffineFirst_Y]
  rfl

@[simp] theorem bothInfinityFirstVAffinePair_X₂ :
    bothInfinityFirstVAffinePair W (tangentPairRight W (affineX W)) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineInput W 2)*
        bothInfinityFirstVMap W (bothInfinityFirstAffineInvT W) := by
  simp only [bothInfinityFirstVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_right]
  change bothInfinityFirstVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairRight W (affineX W))) = _
  rw [bothInfinityFirstVFromAffine_pair,bothInfinityFirstAffineToMixed_right,
    bothInfinityFirstAffineSecond_X,RingHom.map_mul]

@[simp] theorem bothInfinityFirstVAffinePair_Y₂ :
    bothInfinityFirstVAffinePair W (tangentPairRight W (affineY W)) =
      bothInfinityFirstVMap W (bothInfinityFirstAffineInvT W) := by
  simp only [bothInfinityFirstVAffinePair,RingHom.comp_apply,inputInfinityAffinePair_right]
  change bothInfinityFirstVFromAffine W
    (inputInfinityAffineMap W (inputInfinityPairRight W (affineY W))) = _
  rw [bothInfinityFirstVFromAffine_pair,bothInfinityFirstAffineToMixed_right,
    bothInfinityFirstAffineSecond_Y]

/-- The original new-chart output on the actual first-affine reversed overlap. -/
def bothInfinityFirstNewSum : bothInfinityFirstAffineScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (bothInfinityFirstAffineOutput W)) ≫ inputYChartInclusion W

@[reassoc] theorem bothInfinityFirstNewSum_eq :
    bothInfinityFirstAffineInclusion W ≫ bothInfinitySum W = bothInfinityFirstNewSum W := by
  simp only [bothInfinityFirstAffineInclusion,bothInfinitySum,bothInfinityFirstNewSum,
    ← Category.assoc,← Spec.map_comp]
  rfl

private theorem bothInfinityFirstV_affine_compare [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom (bothInfinityFirstVAffinePair W)) ≫ affinePairSum W =
      Spec.map (CommRingCat.ofHom ((bothInfinityFirstVMap W).comp
        (bothInfinityFirstAffineOutput W))) ≫ inputYChartInclusion W := by
  apply affinePairSum_compare_Y (R := BothInfinityFirstVRing W) W (bothInfinityFirstVAffinePair W)
    ((bothInfinityFirstVMap W).comp (bothInfinityFirstAffineOutput W))
  · intro a
    simp only [RingHom.comp_apply,bothInfinityFirstAffineOutput_base,bothInfinityFirstVAffinePair_base]
  · intro b i j
    exact bothInfinityFirstAffine_affine_normalized_cross W
      (bothInfinityFirstVMap W) (bothInfinityFirstVAffinePair W) (bothInfinityFirstVInv W)
      (bothInfinityFirstVAffinePair_base W) (bothInfinityFirstVAffinePair_X₁ W)
      (bothInfinityFirstVAffinePair_Y₁ W) (bothInfinityFirstVAffinePair_X₂ W)
      (bothInfinityFirstVAffinePair_Y₂ W) (bothInfinityFirstVInv_spec W) b i j

def bothInfinityFirstEInv : BothInfinityFirstERing W :=
  bothInfinityFirstEFromNew W (inputInfinityInverse W)

def bothInfinityFirstECoordinates (i : Fin 3) : BothInfinityFirstERing W :=
  bothInfinityFirstEMap W (bothInfinityFirstAffineToMixed W (inputInfinityCoordinates W i))

theorem bothInfinityFirstEInv_spec :
    bothInfinityFirstECoordinates W 2*bothInfinityFirstEInv W = 1 := by
  have h := congrArg (bothInfinityFirstEFromNew W)
    (IsLocalization.Away.mul_invSelf (S := InputInfinityRing W) (inputInfinityDenominator W))
  simp only [RingHom.map_mul,RingHom.map_one,bothInfinityFirstEFromNew_pair] at h
  exact h

def bothInfinityFirstEOldOutput : AffineCoordinateRing W →+* BothInfinityFirstERing W :=
  (bothInfinityFirstEFromNew W).comp (inputInfinitySumRingHom W)

@[simp] theorem bothInfinityFirstEOldOutput_base (a : A) :
    bothInfinityFirstEOldOutput W (algebraMap A (AffineCoordinateRing W) a) =
      bothInfinityFirstEMap W (bothInfinityFirstAffineBase W a) := by
  rw [bothInfinityFirstEOldOutput,RingHom.comp_apply,inputInfinitySumRingHom_base]
  change bothInfinityFirstEFromNew W
    (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)
      (algebraMap A (InputInfinityPairRing W) a)) = _
  rw [bothInfinityFirstEFromNew_pair,bothInfinityFirstAffineToMixed_base]

@[simp] theorem bothInfinityFirstEOldOutput_X :
    bothInfinityFirstEOldOutput W (affineX W) =
      bothInfinityFirstECoordinates W 0*bothInfinityFirstEInv W := by
  simp only [bothInfinityFirstEOldOutput,RingHom.comp_apply,inputInfinitySumRingHom_X,
    inputInfinitySumX,RingHom.map_mul,bothInfinityFirstEFromNew_pair]
  rfl

@[simp] theorem bothInfinityFirstEOldOutput_Y :
    bothInfinityFirstEOldOutput W (affineY W) =
      bothInfinityFirstECoordinates W 1*bothInfinityFirstEInv W := by
  simp only [bothInfinityFirstEOldOutput,RingHom.comp_apply,inputInfinitySumRingHom_Y,
    inputInfinitySumY,RingHom.map_mul,bothInfinityFirstEFromNew_pair]
  rfl

private theorem bothInfinityFirstE_new_compare :
    Spec.map (CommRingCat.ofHom ((bothInfinityFirstEMap W).comp
        (bothInfinityFirstAffineOutput W))) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (bothInfinityFirstEOldOutput W)) ≫ affineChartInclusion W := by
  apply normalizedYZ_compare (R := BothInfinityFirstERing W) W
    (fun i => bothInfinityFirstEMap W (bothInfinityFirstAffineCoordinates W i))
    (bothInfinityFirstECoordinates W)
    (bothInfinityFirstEMap W (bothInfinityFirstAffineYInv W)) (bothInfinityFirstEInv W)
    (bothInfinityFirstAffine_mappedYInv W (bothInfinityFirstEMap W))
    (bothInfinityFirstEInv_spec W)
    (bothInfinityFirstAffine_mixed_cross W (bothInfinityFirstEMap W))
    ((bothInfinityFirstEMap W).comp (bothInfinityFirstAffineOutput W))
    (bothInfinityFirstEOldOutput W)
  · intro a
    simp only [RingHom.comp_apply,bothInfinityFirstAffineOutput_base,bothInfinityFirstEOldOutput_base]
  · simp only [RingHom.comp_apply,bothInfinityFirstAffineOutput_U,RingHom.map_mul]
  · simp only [RingHom.comp_apply,bothInfinityFirstAffineOutput_V,RingHom.map_mul]
  · exact bothInfinityFirstEOldOutput_X W
  · exact bothInfinityFirstEOldOutput_Y W

def bothInfinityFirstOldSum [W.IsElliptic] : bothInfinityFirstAffineScheme W ⟶ projectiveScheme W :=
  bothInfinityFirstAffineToMixedScheme W ≫ inputInfinityPairSum W

private theorem bothInfinityFirstV_agreement [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom (bothInfinityFirstVMap W)) ≫ bothInfinityFirstNewSum W =
      Spec.map (CommRingCat.ofHom (bothInfinityFirstVMap W)) ≫ bothInfinityFirstOldSum W := by
  have hpair : (bothInfinityFirstVFromAffine W).comp (inputInfinityAffineMap W) =
      (bothInfinityFirstVMap W).comp (bothInfinityFirstAffineToMixed W) :=
    RingHom.ext (bothInfinityFirstVFromAffine_pair W)
  calc
    _ = Spec.map (CommRingCat.ofHom ((bothInfinityFirstVMap W).comp
        (bothInfinityFirstAffineOutput W))) ≫ inputYChartInclusion W := by
      simp only [bothInfinityFirstNewSum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinityFirstVAffinePair W)) ≫ affinePairSum W :=
      (bothInfinityFirstV_affine_compare W).symm
    _ = Spec.map (CommRingCat.ofHom (bothInfinityFirstVFromAffine W)) ≫ inputInfinityAffineSum W := by
      simp only [inputInfinityAffineSum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinityFirstVFromAffine W)) ≫
        inputInfinityAffineInclusion W ≫ inputInfinityPairSum W := by
      rw [inputInfinityPairSum_affine]
    _ = _ := by
      simp only [bothInfinityFirstOldSum,bothInfinityFirstAffineToMixedScheme,
        inputInfinityAffineInclusion,← Category.assoc,← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((bothInfinityFirstVFromAffine W).comp
          (inputInfinityAffineMap W))) ≫ inputInfinityPairSum W = _
      rw [hpair]
      rfl

private theorem bothInfinityFirstE_agreement [W.IsElliptic] :
    Spec.map (CommRingCat.ofHom (bothInfinityFirstEMap W)) ≫ bothInfinityFirstNewSum W =
      Spec.map (CommRingCat.ofHom (bothInfinityFirstEMap W)) ≫ bothInfinityFirstOldSum W := by
  have hpair : (bothInfinityFirstEFromNew W).comp
      (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)) =
      (bothInfinityFirstEMap W).comp (bothInfinityFirstAffineToMixed W) :=
    RingHom.ext (bothInfinityFirstEFromNew_pair W)
  calc
    _ = Spec.map (CommRingCat.ofHom ((bothInfinityFirstEMap W).comp
        (bothInfinityFirstAffineOutput W))) ≫ inputYChartInclusion W := by
      simp only [bothInfinityFirstNewSum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinityFirstEOldOutput W)) ≫ affineChartInclusion W :=
      bothInfinityFirstE_new_compare W
    _ = Spec.map (CommRingCat.ofHom (bothInfinityFirstEFromNew W)) ≫ inputInfinitySum W := by
      simp only [inputInfinitySum,← Category.assoc,← Spec.map_comp]
      rfl
    _ = Spec.map (CommRingCat.ofHom (bothInfinityFirstEFromNew W)) ≫
        inputInfinityNewInclusion W ≫ inputInfinityPairSum W := by
      rw [inputInfinityPairSum_new]
    _ = _ := by
      simp only [bothInfinityFirstOldSum,bothInfinityFirstAffineToMixedScheme,
        inputInfinityNewInclusion,← Category.assoc,← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((bothInfinityFirstEFromNew W).comp
          (algebraMap (InputInfinityPairRing W) (InputInfinityRing W)))) ≫ inputInfinityPairSum W = _
      rw [hpair]
      rfl

theorem bothInfinityFirstCover_span :
    Ideal.span ({bothInfinityFirstV W,bothInfinityFirstE W} : Set (BothInfinityFirstAffineRing W)) = ⊤ := by
  have h := congrArg (Ideal.map (bothInfinityFirstAffineToMixed W))
    (inputInfinityCoverGenerators_span_eq_top W)
  simpa only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.map_top,
    bothInfinityFirstAffineToMixed_left] using! h

def bothInfinityFirstCoverGenerators : Fin 2 → BothInfinityFirstAffineRing W :=
  ![bothInfinityFirstV W,bothInfinityFirstE W]

theorem bothInfinityFirstCover_span_range :
    Ideal.span (Set.range (bothInfinityFirstCoverGenerators W)) = ⊤ := by
  simpa only [bothInfinityFirstCoverGenerators,Matrix.range_cons,Matrix.range_empty,
    Set.union_empty,Set.singleton_union] using bothInfinityFirstCover_span W

def bothInfinityFirstOpenCover : (Spec (CommRingCat.of (BothInfinityFirstAffineRing W))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of (BothInfinityFirstAffineRing W))
    (bothInfinityFirstCoverGenerators W) (bothInfinityFirstCover_span_range W)

/-- Agreement with the checked reversed Y×Z sum on the entire actual D(v) overlap. -/
theorem bothInfinityFirstAffine_sum [W.IsElliptic] :
    bothInfinityFirstAffineInclusion W ≫ bothInfinitySum W =
      bothInfinityFirstAffineToMixedScheme W ≫ inputInfinityPairSum W := by
  rw [bothInfinityFirstNewSum_eq]
  change bothInfinityFirstNewSum W = bothInfinityFirstOldSum W
  apply (bothInfinityFirstOpenCover W).openCover.hom_ext
  intro i
  change Fin 2 at i
  fin_cases i
  · exact bothInfinityFirstV_agreement W
  · exact bothInfinityFirstE_agreement W

end VasiuICM.WeierstrassCubic
