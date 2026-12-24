import RequestProject.Vasiu.AwayIndependentRationalIntegralLimitAction
import RequestProject.Vasiu.AwayOriginalFullIndependentGenericIso
import RequestProject.Vasiu.AwayOriginalRepresentedLimitAction
import RequestProject.Vasiu.OriginalPrescribedCoefficientMatrixSquare

/-! The same represented integral subgroup acts on both models. Equivariance
is proved from the genuine finite coefficient square, not used to define the
independent rational action. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
attribute [local instance] originalLocalRatAlgebra

/-- The integral and rational stages use the very same numeric residue map;
only the proofs of positivity/coprimality differ. -/
theorem awayIndependentRationalIntegralResidue_original
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalIntegralResidue p hp
      (originalIndexToAwayNumerical p hp hp5 i) g =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i g := rfl

theorem awayIndependentRationalIntegralStageMap_coefficient
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalIntegralStageMap p hp g (originalIndexToAwayNumerical p hp hp5 i) ≫
      awayOriginalRationalPrescribedStageMap p hp i =
    awayOriginalRationalPrescribedStageMap p hp i ≫ awayIntegralLevelOriginalStageMap p hp hp5 g i := by
  let D := originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property
  let E := originalPrescribedDrinfeldAlgebra ℚ
    (originalIndexToRational (basePrime p hp).localRing i).val
    (originalIndexToRational (basePrime p hp).localRing i).property
  let A := awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹
  have hr : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq (Eq.refl i.val.val))
      (ZMod i.val.val)) A = A := by
    simp only [ZMod.castHom_self, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]
  have h := originalPrescribedCoefficientStageMap_matrix (basePrime p hp).localRing ℚ
    D E rfl i.property i.property A A hr
  change originalStageMatrixMap ℚ E i.property A ≫
      originalPrescribedCoefficientStageMap (basePrime p hp).localRing ℚ D E rfl =
    originalPrescribedCoefficientStageMap (basePrime p hp).localRing ℚ D E rfl ≫
      originalStageMatrixMap (basePrime p hp).localRing D i.property A
  exact h.symm

/-- The forgetful projection of the genuine arithmetic generic fibre,
expressed on the independent rational object. This is NOT an action definition. -/
def awayIndependentRationalToOriginalLimit :
    awayIndependentRationalLimitScheme p ⟶ originalPrescribedDrinfeldLimitScheme (basePrime p hp).localRing :=
  (awayOriginalFullIndependentGenericIso p hp hp5).inv ≫
    ICMGeometry.genericFibreProj (awayOriginalLimitArithmeticMap p hp)

@[reassoc] theorem awayIndependentRationalToOriginalLimit_projection
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    awayIndependentRationalToOriginalLimit p hp hp5 ≫
      originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i =
    awayIndependentRationalLimitProjection p (originalIndexToAwayNumerical p hp hp5 i) ≫
      awayOriginalRationalPrescribedStageMap p hp i := by
  apply (cancel_epi (awayOriginalFullIndependentGenericIso p hp hp5).hom).mp
  simpa only [awayIndependentRationalToOriginalLimit, Category.assoc,
    Iso.hom_inv_id_assoc] using
    (awayOriginalFullIndependentGenericIso_originalStage_square p hp hp5 i).symm

@[reassoc] theorem awayIndependentRationalIntegralLimitMap_forget
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIndependentRationalIntegralLimitMap p hp g ≫ awayIndependentRationalToOriginalLimit p hp hp5 =
    awayIndependentRationalToOriginalLimit p hp hp5 ≫ awayIntegralLevelOriginalLimitMap p hp hp5 g := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit (basePrime p hp).localRing).hom_ext
  intro i
  change _ ≫ originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i.unop =
    _ ≫ originalPrescribedDrinfeldLimitProjection (basePrime p hp).localRing i.unop
  rw [Category.assoc, awayIndependentRationalToOriginalLimit_projection,
    ← Category.assoc, awayIndependentRationalIntegralLimitMap_projection,
    Category.assoc, awayIndependentRationalIntegralStageMap_coefficient,
    Category.assoc, awayIntegralLevelOriginalLimitMap_projection]
  unfold awayIntegralLevelOriginalLimitLeg
  simp only [Category.assoc, awayIndependentRationalToOriginalLimit_projection_assoc]

/-- Actual generic-fibre equivariance, with no extra compatibility premise. -/
theorem awayIndependentRationalIntegralLimitMap_equivariant
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    ICMGeometry.genericFibreMap (awayIntegralLevelOriginalLimitMap p hp hp5 g)
      (awayIntegralLevelOriginalLimitMap_ground p hp hp5 g) ≫
      (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      awayIndependentRationalIntegralLimitMap p hp g := by
  let e := awayOriginalFullIndependentGenericIso p hp hp5
  have he : e.inv ≫ ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp) =
      awayIndependentRationalGenericStructure p hp hp5 := by
    rw [← awayOriginalFullIndependentGenericIso_over p hp hp5]
    change e.inv ≫ e.hom ≫ awayIndependentRationalGenericStructure p hp hp5 = _
    rw [Iso.inv_hom_id_assoc]
  change ICMGeometry.genericFibreMap (awayIntegralLevelOriginalLimitMap p hp hp5 g)
    (awayIntegralLevelOriginalLimitMap_ground p hp hp5 g) ≫ e.hom =
    e.hom ≫ awayIndependentRationalIntegralLimitMap p hp g
  apply (cancel_mono e.inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply ICMGeometry.genericFibre_hom_ext
  · simp only [Category.assoc, Category.comp_id, ICMGeometry.genericFibreMap_proj]
    have h := congrArg (fun f => e.hom ≫ f)
      (awayIndependentRationalIntegralLimitMap_forget p hp hp5 g)
    simpa only [e, awayIndependentRationalToOriginalLimit, Category.assoc,
      Iso.hom_inv_id_assoc] using! h.symm
  · simp only [Category.assoc, Category.comp_id, ICMGeometry.genericFibreMap_struct]
    change ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp) =
      e.hom ≫ awayIndependentRationalIntegralLimitMap p hp g ≫
        e.inv ≫ ICMGeometry.genericFibreStruct (awayOriginalLimitArithmeticMap p hp)
    rw [he, awayIndependentRationalIntegralLimitMap_ground]
    exact (awayOriginalFullIndependentGenericIso_over p hp hp5).symm

/-- The original full represented action restricts to exactly the action
used above, not a newly supplied integral-subgroup homomorphism. -/
theorem awayIndependentRationalIntegralLimitMap_fullRestriction
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    (awayOriginalRepresentedLimitAction p hp hp5 g.val).asIso.hom.left =
      awayIntegralLevelOriginalLimitMap p hp hp5 g :=
  awayOriginalRepresentedLimitAction_integral_hom p hp hp5 g
/-- Equivariance stated literally for the already-constructed FULL represented
original action, evaluated on an integral subgroup element. -/
theorem awayIndependentRationalIntegralAction_fullEquivariant
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    ICMGeometry.genericFibreMap
      (awayOriginalRepresentedLimitAction p hp hp5 g.val).asIso.hom.left
      (awayOriginalRepresentedLimitAction p hp hp5 g.val).asIso.hom.w ≫
        (awayOriginalFullIndependentGenericIso p hp hp5).hom =
    (awayOriginalFullIndependentGenericIso p hp hp5).hom ≫
      (awayIndependentRationalIntegralLimitAction p hp hp5 g).asIso.hom.left := by
  simpa only [awayOriginalRepresentedLimitAction_integral_hom] using!
    awayIndependentRationalIntegralLimitMap_equivariant p hp hp5 g

end VasiuICM
#print axioms VasiuICM.awayIndependentRationalIntegralStageMap_coefficient
#print axioms VasiuICM.awayIndependentRationalIntegralLimitMap_equivariant
#print axioms VasiuICM.awayIndependentRationalIntegralLimitMap_fullRestriction

#print axioms VasiuICM.awayIndependentRationalIntegralAction_fullEquivariant
