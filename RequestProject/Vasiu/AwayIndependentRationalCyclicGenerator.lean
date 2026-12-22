import RequestProject.Vasiu.AwayIndependentRationalLimitReceiver
import RequestProject.Vasiu.OriginalCyclicSwapFiniteRelation

/-! Direct prime-to-p rational cyclic and swap operations. Every finite map
is constructed over ℚ; no generic-fibre comparison is used to define them. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
def awayRationalDegreeUnit (d : ℕ) (hd : 2 ≤ d) : IsUnit (d : CoordinateRing ℚ) := by
  have hn : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hd))
  simpa only [map_natCast] using!
    (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ (CoordinateRing ℚ))

variable (p : ℕ) (d : ℕ) (hd : 2 ≤ d) (hdp : Nat.Coprime d p)

def awayRationalDegreeRaise (i : AwayRationalDrinfeldIndex p) : AwayRationalDrinfeldIndex p :=
  ⟨d*i.val, le_trans hd (Nat.le_mul_of_pos_right d (lt_of_lt_of_le (by decide : 0 < 2) i.two_le)),
    dvd_mul_of_dvd_right i.three_dvd d, hdp.mul_left i.coprime⟩

theorem awayRationalDegreeRaise_monotone :
    Monotone (awayRationalDegreeRaise p d hd hdp) := fun _ _ h => Nat.mul_dvd_mul_left d h

theorem awayRationalDegreeRaise_le (i : AwayRationalDrinfeldIndex p) :
    i ≤ awayRationalDegreeRaise p d hd hdp i := dvd_mul_left i.val d

def awayIndependentRationalCyclicStageMap (i : AwayRationalDrinfeldIndex p) :
    Spec (.of (awayIndependentRationalStage p (awayRationalDegreeRaise p d hd hdp i)).carrier) ⟶
      Spec (.of (awayIndependentRationalStage p i).carrier) :=
  originalCyclicRaisedStageMap ℚ d hd (awayRationalDegreeUnit d hd) i.toRational

def awayIndependentRationalCyclicLeg (i : AwayRationalDrinfeldIndex p) :=
  awayIndependentRationalLimitProjection p (awayRationalDegreeRaise p d hd hdp i) ≫
    awayIndependentRationalCyclicStageMap p d hd hdp i

theorem awayIndependentRationalCyclicLeg_compat
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    awayIndependentRationalCyclicLeg p d hd hdp j ≫ awayIndependentRationalTransition p h =
      awayIndependentRationalCyclicLeg p d hd hdp i := by
  unfold awayIndependentRationalCyclicLeg awayIndependentRationalCyclicStageMap
    awayIndependentRationalTransition
  rw [Category.assoc, originalCyclicRaisedStageMap_compat ℚ d hd (awayRationalDegreeUnit d hd)
    (show i.toRational ≤ j.toRational from h), ← Category.assoc]
  change (awayIndependentRationalLimitProjection p (awayRationalDegreeRaise p d hd hdp j) ≫
    awayIndependentRationalTransition p (awayRationalDegreeRaise_monotone p d hd hdp h)) ≫ _ = _
  rw [awayIndependentRationalLimitProjection_compat]

def awayIndependentRationalCyclicLimitMap :
    awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p :=
  awayIndependentRationalLimitLift p (awayIndependentRationalCyclicLeg p d hd hdp)
    (awayIndependentRationalCyclicLeg_compat p d hd hdp)

@[reassoc] theorem awayIndependentRationalCyclicLimitMap_projection (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalCyclicLimitMap p d hd hdp ≫ awayIndependentRationalLimitProjection p i =
      awayIndependentRationalLimitProjection p (awayRationalDegreeRaise p d hd hdp i) ≫
        awayIndependentRationalCyclicStageMap p d hd hdp i :=
  awayIndependentRationalLimitLift_projection p _ _ i

/-- Independent swap, also built from actual rational finite-stage maps. -/
def awayIndependentRationalSwapLeg (i : AwayRationalDrinfeldIndex p) :=
  awayIndependentRationalLimitProjection p i ≫ originalStageSwapMap ℚ (awayIndependentRationalStage p i)

theorem awayIndependentRationalSwapLeg_compat
    {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    awayIndependentRationalSwapLeg p j ≫ awayIndependentRationalTransition p h =
      awayIndependentRationalSwapLeg p i := by
  unfold awayIndependentRationalSwapLeg awayIndependentRationalTransition
  rw [Category.assoc, originalStageSwapMap_transition ℚ h i.three_dvd, ← Category.assoc]
  change (awayIndependentRationalLimitProjection p j ≫ awayIndependentRationalTransition p h) ≫ _ = _
  rw [awayIndependentRationalLimitProjection_compat]

def awayIndependentRationalSwapLimitMap :
    awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p :=
  awayIndependentRationalLimitLift p (awayIndependentRationalSwapLeg p)
    (awayIndependentRationalSwapLeg_compat p)

@[reassoc] theorem awayIndependentRationalSwapLimitMap_projection (i : AwayRationalDrinfeldIndex p) :
    awayIndependentRationalSwapLimitMap p ≫ awayIndependentRationalLimitProjection p i =
      awayIndependentRationalLimitProjection p i ≫ originalStageSwapMap ℚ (awayIndependentRationalStage p i) :=
  awayIndependentRationalLimitLift_projection p _ _ i

theorem awayIndependentRationalSwapLimitMap_involution :
    awayIndependentRationalSwapLimitMap p ≫ awayIndependentRationalSwapLimitMap p = 𝟙 _ := by
  apply awayIndependentRationalLimit_hom_ext p
  intro i
  simp only [Category.assoc, awayIndependentRationalSwapLimitMap_projection,
    awayIndependentRationalSwapLimitMap_projection_assoc,
    originalStageSwapMap_involution, Category.id_comp]
  exact Category.comp_id _

theorem awayIndependentRationalCyclicSwap_relation :
    awayIndependentRationalCyclicLimitMap p d hd hdp ≫ awayIndependentRationalSwapLimitMap p ≫
      awayIndependentRationalCyclicLimitMap p d hd hdp ≫ awayIndependentRationalSwapLimitMap p = 𝟙 _ := by
  apply awayIndependentRationalLimit_hom_ext p
  intro i
  simp only [Category.assoc, awayIndependentRationalSwapLimitMap_projection,
    awayIndependentRationalCyclicLimitMap_projection,
    awayIndependentRationalSwapLimitMap_projection_assoc,
    awayIndependentRationalCyclicLimitMap_projection_assoc, Category.id_comp]
  have hf := originalCyclicSwapFiniteRelation_produced ℚ d hd (awayRationalDegreeUnit d hd) i.toRational
  change awayIndependentRationalLimitProjection p
    (awayRationalDegreeRaise p d hd hdp (awayRationalDegreeRaise p d hd hdp i)) ≫
    (originalCyclicRaisedStageMap ℚ d hd (awayRationalDegreeUnit d hd)
      (originalThreeLevelDegreeRaise ℚ d hd (awayRationalDegreeUnit d hd) i.toRational) ≫
    originalStageSwapMap ℚ _ ≫ originalCyclicRaisedStageMap ℚ d hd (awayRationalDegreeUnit d hd) i.toRational ≫
    originalStageSwapMap ℚ _) = _
  rw [hf]
  exact awayIndependentRationalLimitProjection_compat p
    (le_trans (awayRationalDegreeRaise_le p d hd hdp i)
      (awayRationalDegreeRaise_le p d hd hdp (awayRationalDegreeRaise p d hd hdp i)))

def awayIndependentRationalCyclicLimitIso :
    awayIndependentRationalLimitScheme p ≅ awayIndependentRationalLimitScheme p :=
  involutiveConjugateInverseIso (awayIndependentRationalSwapLimitMap p)
    (awayIndependentRationalCyclicLimitMap p d hd hdp)
    (awayIndependentRationalSwapLimitMap_involution p)
    (awayIndependentRationalCyclicSwap_relation p d hd hdp)

@[simp] theorem awayIndependentRationalCyclicLimitIso_hom :
    (awayIndependentRationalCyclicLimitIso p d hd hdp).hom =
      awayIndependentRationalCyclicLimitMap p d hd hdp := rfl
@[simp] theorem awayIndependentRationalCyclicLimitIso_inv :
    (awayIndependentRationalCyclicLimitIso p d hd hdp).inv =
      awayIndependentRationalSwapLimitMap p ≫ awayIndependentRationalCyclicLimitMap p d hd hdp ≫
        awayIndependentRationalSwapLimitMap p := rfl
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalCyclicLimitMap_projection
#print axioms VasiuICM.awayIndependentRationalCyclicLimitIso
#print axioms VasiuICM.awayIndependentRationalCyclicLimitIso_inv
