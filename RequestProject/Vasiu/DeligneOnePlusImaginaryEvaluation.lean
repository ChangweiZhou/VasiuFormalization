import RequestProject.Vasiu.AdjointHodgeOnePlusEvaluation

/-! Actual Deligne-torus points and the original modular Hodge morphism at
1+i. This records an evaluation, not an unproved full-Hom orbit identification. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura

namespace DeligneTorus

theorem exists_complexUnit_real_point (z : ℂˣ) :
    ∃ q : affineGroup.Points ℝ,
      Hom.pointsMap inclusion q = complexUnitsToRepresentedGL2RealPoints z :=
  (mem_closedSubgroup_real_points_iff_complex_unit_image
    (complexUnitsToRepresentedGL2RealPoints z)).mpr ⟨z, rfl⟩

def complexUnitRealPoint (z : ℂˣ) : affineGroup.Points ℝ :=
  Classical.choose (exists_complexUnit_real_point z)

theorem inclusion_complexUnitRealPoint (z : ℂˣ) :
    Hom.pointsMap inclusion (complexUnitRealPoint z) =
      complexUnitsToRepresentedGL2RealPoints z :=
  Classical.choose_spec (exists_complexUnit_real_point z)
end DeligneTorus

/-- The actual real matrix obtained by evaluating the original Hodge Hom. -/
def hComplexUnitMatrix (z : ℂˣ) : RealGL2 :=
  affineGroupPointsMulEquiv (Fin 2) ℝ
    (affineGroupBaseChangePointsMulEquiv (Fin 2) ℚ ℝ ℝ
      (Hom.pointsMap h (DeligneTorus.complexUnitRealPoint z)))

theorem hComplexUnitMatrix_eq (z : ℂˣ) :
    hComplexUnitMatrix z = complexUnitsToGL2 z := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [hComplexUnitMatrix, affineGroupBaseChangePointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  change (Hom.pointsMap h (DeligneTorus.complexUnitRealPoint z))
    ((1 : ℝ) ⊗ₜ[ℚ] entry (Fin 2) ℚ i j) = _
  rw [Hom.pointsMap_apply, h_tmul_entry]
  have he := congrArg
    (fun q : (affineGroup (Fin 2) ℝ).Points ℝ => q (entry (Fin 2) ℝ i j))
    (DeligneTorus.inclusion_complexUnitRealPoint z)
  simp only [complexUnitsToRepresentedGL2RealPoints,
    affineGroupPointsMulEquiv, affineGroupPointsEquiv,
    pointsEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at he
  change _ = pointOfMatrix (Fin 2) ℝ (complexUnitsToGL2 z) (entry (Fin 2) ℝ i j) at he
  rw [pointOfMatrix_entry] at he
  exact he

def onePlusImaginaryUnit : ℂˣ := Units.mk0 (1 + Complex.I) (by
  intro he
  have hh := congrArg Complex.re he
  norm_num at hh)

theorem h_onePlusImaginary_matrix :
    (hComplexUnitMatrix onePlusImaginaryUnit : StandardModularHodgePeriod.HodgeMatrix) =
      1 + (hImaginaryMatrix : StandardModularHodgePeriod.HodgeMatrix) := by
  rw [hComplexUnitMatrix_eq, hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexUnitsToGL2, onePlusImaginaryUnit, complexImaginaryUnit,
      complexMultiplicationMatrix, Matrix.one_apply]

/-- Conjugating the actual 1+i evaluation gives exactly the faithful I+J
matrix, at the selected real conjugator of the original Hodge carrier. -/
theorem h_onePlusImaginary_conjugate (J : HodgeDomain) :
    hodgeConjugator J.val J.property * hComplexUnitMatrix onePlusImaginaryUnit *
      (hodgeConjugator J.val J.property)⁻¹ = hodgeOnePlusMatrix J := by
  apply Units.ext
  change (hodgeConjugator J.val J.property : StandardModularHodgePeriod.HodgeMatrix) *
    (hComplexUnitMatrix onePlusImaginaryUnit : StandardModularHodgePeriod.HodgeMatrix) *
      ((hodgeConjugator J.val J.property)⁻¹ : RealGL2) = 1 + (J.val : StandardModularHodgePeriod.HodgeMatrix)
  rw [h_onePlusImaginary_matrix, mul_add, add_mul]
  have he := congrArg (fun g : RealGL2 => (g : StandardModularHodgePeriod.HodgeMatrix))
    (hodgeConjugator_spec J.val J.property)
  change (J.val : StandardModularHodgePeriod.HodgeMatrix) =
    (hodgeConjugator J.val J.property : StandardModularHodgePeriod.HodgeMatrix) *
      (hImaginaryMatrix : StandardModularHodgePeriod.HodgeMatrix) *
        ((hodgeConjugator J.val J.property)⁻¹ : RealGL2) at he
  rw [mul_one, Units.mul_inv, ← he]

#print axioms DeligneTorus.inclusion_complexUnitRealPoint
#print axioms hComplexUnitMatrix_eq
#print axioms h_onePlusImaginary_matrix
#print axioms h_onePlusImaginary_conjugate
end VasiuICM
