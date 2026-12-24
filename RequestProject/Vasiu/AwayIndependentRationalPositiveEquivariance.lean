import RequestProject.Vasiu.AwayIndependentRationalIntegralEquivariance
import RequestProject.Vasiu.AwayIndependentRationalPositiveGenerator
import RequestProject.Vasiu.OriginalPrescribedCoefficientCyclicSquare
import RequestProject.Vasiu.AwayOriginalRepresentedPositiveDegreeReadback

/-! Genuine coefficient-change equivariance for the independently constructed
rational positive generators. The finite square is proved in the imported
cyclic coefficient theorem; it is not an assumption of any final endpoint. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
attribute [local instance] originalLocalRatAlgebra

theorem awayRationalDegreeRaise_original (d : ℕ) (hd : 2 ≤ d) (hdp : Nat.Coprime d p)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    awayRationalDegreeRaise p d hd hdp (originalIndexToAwayNumerical p hp hp5 i) =
      originalIndexToAwayNumerical p hp hp5
        (originalThreeLevelDegreeRaise (basePrime p hp).localRing d hd
          (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) i) := rfl

theorem awayIndependentRationalCyclicStageMap_coefficient
    (d : ℕ) (hd : 2 ≤ d) (hdp : Nat.Coprime d p)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    awayIndependentRationalCyclicStageMap p d hd hdp (originalIndexToAwayNumerical p hp hp5 i) ≫
      awayOriginalRationalPrescribedStageMap p hp i =
    awayOriginalRationalPrescribedStageMap p hp
      (originalThreeLevelDegreeRaise (basePrime p hp).localRing d hd
        (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) i) ≫
    originalCyclicRaisedStageMap (basePrime p hp).localRing d hd
      (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) i := by
  let R := (basePrime p hp).localRing
  let hu := modularCoordinate_natCast_isUnit_of_coprime p hp d hdp
  let j := originalThreeLevelDegreeRaise R d hd hu i
  let D := originalPrescribedDrinfeldAlgebra R j.val j.property
  let E := originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational R j).val
    (originalIndexToRational R j).property
  let F := originalPrescribedDrinfeldAlgebra R i.val i.property
  let H := originalPrescribedDrinfeldAlgebra ℚ (originalIndexToRational R i).val
    (originalIndexToRational R i).property
  letI : NeZero d := ⟨by omega⟩
  letI := originalThreeLevel_div_three_neZero R i
  have hi : j.val.val = d*(3*(i.val.val/3)) := originalThreeLevelDegreeRaise_cyclicIndex R d hd hu i
  have hiQ : (originalIndexToRational R j).val.val = d*(3*(i.val.val/3)) := hi
  have ht : i.val.val = 3*(i.val.val/3) := originalThreeLevel_eq_three_mul_div R i
  have htQ : (originalIndexToRational R i).val.val = 3*(i.val.val/3) := ht
  have hs := originalPrescribedCoefficientStageMap_cyclicOutgoing R ℚ D E F H rfl rfl
    d (i.val.val/3) hd hi hiQ ht htQ
  change originalCyclicOutgoingMap ℚ E d (i.val.val/3) hd hiQ H htQ ≫
    originalPrescribedCoefficientStageMap R ℚ F H rfl =
    originalPrescribedCoefficientStageMap R ℚ D E rfl ≫
      originalCyclicOutgoingMap R D d (i.val.val/3) hd hi F ht
  exact hs.symm

@[reassoc] theorem awayIndependentRationalCyclicLimitMap_forget
    (d : ℕ) (hd : 2 ≤ d) (hdp : Nat.Coprime d p) :
    awayIndependentRationalCyclicLimitMap p d hd hdp ≫ awayIndependentRationalToOriginalLimit p hp hp5 =
    awayIndependentRationalToOriginalLimit p hp hp5 ≫
      originalCyclicOutgoingLimitMap (basePrime p hp).localRing d hd
        (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit (basePrime p hp).localRing).hom_ext
  intro k
  let i := k.unop
  let j := originalThreeLevelDegreeRaise (basePrime p hp).localRing d hd
    (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) i
  change _ ≫ originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i =
    _ ≫ originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i
  rw [Category.assoc, awayIndependentRationalToOriginalLimit_projection,
    ← Category.assoc, awayIndependentRationalCyclicLimitMap_projection,
    Category.assoc, awayIndependentRationalCyclicStageMap_coefficient]
  change awayIndependentRationalLimitProjection p (originalIndexToAwayNumerical p hp hp5 j) ≫
    awayOriginalRationalPrescribedStageMap p hp j ≫
      originalCyclicRaisedStageMap (basePrime p hp).localRing d hd
        (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) i = _
  rw [Category.assoc, originalCyclicOutgoingLimitMap_projection]
  unfold originalCyclicOutgoingLimitLeg
  simp only [awayIndependentRationalToOriginalLimit_projection_assoc]
  rfl

/-- A reusable genuine generic-fibre receiver. Its compatibility premise is
supplied by the preceding projection calculation for the actual generator. -/
theorem awayIndependentRationalMap_equivariant_of_forget
    (f : originalPrescribedDrinfeldLimitScheme (basePrime p hp).localRing ⟶
      originalPrescribedDrinfeldLimitScheme (basePrime p hp).localRing)
    (hf : f ≫ awayOriginalLimitArithmeticMap p hp = awayOriginalLimitArithmeticMap p hp)
    (v : awayIndependentRationalLimitScheme p ⟶ awayIndependentRationalLimitScheme p)
    (hv : v ≫ awayIndependentRationalGenericStructure p hp hp5 =
      awayIndependentRationalGenericStructure p hp hp5)
    (hq : v ≫ awayIndependentRationalToOriginalLimit p hp hp5 =
      awayIndependentRationalToOriginalLimit p hp hp5 ≫ f) :
    ICMGeometry.genericFibreMap f hf ≫ (awayOriginalFullIndependentGenericIso p hp hp5).hom =
      (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫ v := by
  let e := awayOriginalFullIndependentGenericIso p hp hp5
  have he : e.inv ≫ ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp) =
      awayIndependentRationalGenericStructure p hp hp5 := by
    rw [← awayOriginalFullIndependentGenericIso_over p hp hp5]
    change e.inv ≫ e.hom ≫ awayIndependentRationalGenericStructure p hp hp5 = _
    rw [Iso.inv_hom_id_assoc]
  change ICMGeometry.genericFibreMap f hf ≫ e.hom = e.hom ≫ v
  apply (cancel_mono e.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply ICMGeometry.genericFibre_hom_ext
  · simp only [Category.assoc, Category.comp_id, ICMGeometry.genericFibreMap_proj]
    have h := congrArg (fun z => e.hom ≫ z) hq
    simpa only [e, awayIndependentRationalToOriginalLimit, Category.assoc,
      Iso.hom_inv_id_assoc] using h.symm
  · simp only [Category.assoc, Category.comp_id, ICMGeometry.genericFibreMap_struct]
    change ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp) =
      e.hom ≫ v ≫ e.inv ≫ ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp)
    rw [he, hv]
    exact (awayOriginalFullIndependentGenericIso_over p hp hp5).symm

theorem awayIndependentRationalCyclicLimitMap_equivariant
    (d : ℕ) (hd : 2 ≤ d) (hdp : Nat.Coprime d p) :
    ICMGeometry.genericFibreMap
      (originalCyclicOutgoingLimitMap (basePrime p hp).localRing d hd
        (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp))
      (originalCyclicOutgoingLimitMap_ground (basePrime p hp).localRing d hd
        (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp)) ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalCyclicLimitMap p d hd hdp :=
  awayIndependentRationalMap_equivariant_of_forget p hp hp5 _ _ _
    (awayIndependentRationalCyclicLimitMap_ground p hp hp5 d hd hdp)
    (awayIndependentRationalCyclicLimitMap_forget p hp hp5 d hd hdp)

@[reassoc] theorem awayIndependentRationalPositiveLimitMap_forget
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    (awayIndependentRationalPositiveLimitIso p d hd hdp).hom ≫
      awayIndependentRationalToOriginalLimit p hp hp5 =
    awayIndependentRationalToOriginalLimit p hp hp5 ≫
      originalPositiveDegreeLimitMap (basePrime p hp).localRing (awayPrimePositiveDegree p hp d hd hdp) := by
  by_cases h : d = 1
  · subst d
    have ha : awayPrimePositiveDegree p hp 1 hd hdp = 1 := Subtype.ext rfl
    simp only [awayIndependentRationalPositiveLimitIso, dite_true, Iso.refl_hom,
      ha, originalPositiveDegreeLimitMap_one, Category.id_comp, Category.comp_id]
  · have htwo : 2 ≤ d := by omega
    rw [originalPositiveDegreeLimitMap_of_two_le _ _ htwo]
    simp only [awayIndependentRationalPositiveLimitIso, h, dite_false,
      awayIndependentRationalCyclicLimitIso_hom]
    exact awayIndependentRationalCyclicLimitMap_forget p hp hp5 d htwo hdp

theorem awayIndependentRationalPositiveLimitMap_equivariant
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    ICMGeometry.genericFibreMap
      (originalPositiveDegreeLimitMap (basePrime p hp).localRing (awayPrimePositiveDegree p hp d hd hdp))
      (originalPositiveDegreeLimitMap_ground (basePrime p hp).localRing (awayPrimePositiveDegree p hp d hd hdp)) ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      (awayIndependentRationalPositiveLimitIso p d hd hdp).hom :=
  awayIndependentRationalMap_equivariant_of_forget p hp hp5 _ _ _
    (awayIndependentRationalPositiveLimitIso_ground p hp hp5 d hd hdp)
    (awayIndependentRationalPositiveLimitMap_forget p hp hp5 d hd hdp)

/-- Exact diagonal generator of the original FULL represented group. -/
theorem awayIndependentRationalPositiveAction_fullEquivariant
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    ICMGeometry.genericFibreMap
      (awayOriginalRepresentedLimitAction p hp hp5 (awayOriginalPositiveDegreePoint p hp d hd)).asIso.hom.left
      (awayOriginalRepresentedLimitAction p hp hp5 (awayOriginalPositiveDegreePoint p hp d hd)).asIso.hom.w ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      (awayIndependentRationalPositiveLimitAut p hp hp5 d hd hdp).asIso.hom.left := by
  simpa only [awayOriginalRepresentedLimitAction_positiveDegree_hom p hp hp5 d hd hdp,
    awayIndependentRationalPositiveLimitAut_hom] using
    awayIndependentRationalPositiveLimitMap_equivariant p hp hp5 d hd hdp
end VasiuICM
#print axioms VasiuICM.awayIndependentRationalCyclicStageMap_coefficient
#print axioms VasiuICM.awayIndependentRationalPositiveLimitMap_equivariant
#print axioms VasiuICM.awayIndependentRationalPositiveAction_fullEquivariant
