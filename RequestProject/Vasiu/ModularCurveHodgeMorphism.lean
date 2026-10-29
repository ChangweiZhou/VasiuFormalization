import Mathlib.Algebra.Algebra.Rat
import RequestProject.Vasiu.DeligneTorusHopfIdeal
import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.PerfectAlternating

/-!
# The modular-curve Hodge morphism

This file constructs the standard morphism from the Deligne torus to the real
base change of `GL_2/Q`.  On coordinate functions it is the matrix of complex
multiplication, so the map is the concrete `g = 1` Hodge morphism required by
R1B rather than a caller-supplied datum map.
-/

namespace VasiuICM

namespace ModularCurveShimura

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℝ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℝ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℝ

noncomputable abbrev rationalGroup :=
  GeneralLinearCoordinate.affineGroup (Fin 2) ℚ

noncomputable abbrev realBaseChange := rationalGroup.baseChange ℝ

/-- The direct `GL_2/R` model mapped to the scalar extension of `GL_2/Q`. -/
noncomputable def realLinearToBaseChange :
    AffineGroupHopf.Hom
      (GeneralLinearCoordinate.affineGroup (Fin 2) ℝ)
      realBaseChange :=
  (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 2) ℚ ℝ).toBialgHom

/-- The standard modular-curve Hodge morphism, given by complex
multiplication on the real plane. -/
noncomputable def h :
    AffineGroupHopf.Hom DeligneTorus.affineGroup realBaseChange :=
  AffineGroupHopf.Hom.comp realLinearToBaseChange DeligneTorus.inclusion

/-- The rational universal matrix coordinates pull back to the corresponding
real matrix-shape coordinates. -/
theorem h_tmul_entry (i j : Fin 2) :
    h ((1 : ℝ) ⊗ₜ[ℚ]
      GeneralLinearCoordinate.entry (Fin 2) ℚ i j) =
      DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j) := by
  simp only [h, realLinearToBaseChange, AffineGroupHopf.Hom.comp]
  change DeligneTorus.inclusion
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) ℚ ℝ
      ((1 : ℝ) ⊗ₜ[ℚ]
        GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry]
  simp

/-- The matrix obtained from the Hodge morphism at the point `i`. -/
noncomputable def hImaginaryMatrix :
    Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ
    (GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
      (Fin 2) ℚ ℝ ℝ
      (AffineGroupHopf.Hom.pointsMap h DeligneTorus.imaginaryRealPoint))

theorem hImaginaryMatrix_eq_complexMultiplication :
    hImaginaryMatrix = complexUnitsToGL2 complexImaginaryUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [hImaginaryMatrix,
    GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  change
    (AffineGroupHopf.Hom.pointsMap h DeligneTorus.imaginaryRealPoint)
      ((1 : ℝ) ⊗ₜ[ℚ]
        GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = _
  rw [AffineGroupHopf.Hom.pointsMap_apply, h_tmul_entry]
  have himage := congrArg
    (fun q : (GeneralLinearCoordinate.affineGroup (Fin 2) ℝ).Points ℝ =>
      q (GeneralLinearCoordinate.entry (Fin 2) ℝ i j))
    DeligneTorus.inclusion_imaginaryRealPoint
  simp only [complexUnitsToRepresentedGL2RealPoints,
    GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] at himage
  change _ = GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℝ
    (complexUnitsToGL2 complexImaginaryUnit)
      (GeneralLinearCoordinate.entry (Fin 2) ℝ i j) at himage
  rw [GeneralLinearCoordinate.pointOfMatrix_entry] at himage
  exact himage

theorem hImaginaryMatrix_sq :
    (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ) * hImaginaryMatrix =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexUnitsToGL2, complexImaginaryUnit,
      complexMultiplicationMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- A real endomorphism has Hodge type `{(-1,0),(0,-1)}` precisely when it
is a complex structure. -/
def IsWeightMinusOneHodgeComplexStructure
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : Module.End ℝ V) : Prop :=
  J.comp J = -LinearMap.id

/-- The complex structure on the standard real plane induced by `h(i)`. -/
noncomputable def standardHodgeComplexStructure :
    Module.End ℝ (Fin 2 → ℝ) :=
  Matrix.toLin' (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ)

theorem standardHodgeComplexStructure_isWeightMinusOne :
    IsWeightMinusOneHodgeComplexStructure standardHodgeComplexStructure := by
  rw [IsWeightMinusOneHodgeComplexStructure, standardHodgeComplexStructure,
    ← Matrix.toLin'_mul, hImaginaryMatrix_sq, map_neg,
    Matrix.toLin'_one]

theorem standardHodgeComplexStructure_apply_zero (v : Fin 2 → ℝ) :
    standardHodgeComplexStructure v 0 = -v 1 := by
  rw [standardHodgeComplexStructure, Matrix.toLin'_apply,
    hImaginaryMatrix_eq_complexMultiplication]
  simp [complexUnitsToGL2, complexImaginaryUnit,
    complexMultiplicationMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem standardHodgeComplexStructure_apply_one (v : Fin 2 → ℝ) :
    standardHodgeComplexStructure v 1 = v 0 := by
  rw [standardHodgeComplexStructure, Matrix.toLin'_apply,
    hImaginaryMatrix_eq_complexMultiplication]
  simp [complexUnitsToGL2, complexImaginaryUnit,
    complexMultiplicationMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem standardSymplectic_hodge_invariant (v w : Fin 2 → ℝ) :
    standardSymplecticOn ℝ (standardHodgeComplexStructure v)
        (standardHodgeComplexStructure w) =
      standardSymplecticOn ℝ v w := by
  rw [standardSymplecticOn_apply, standardSymplecticOn_apply,
    standardHodgeComplexStructure_apply_zero,
    standardHodgeComplexStructure_apply_one,
    standardHodgeComplexStructure_apply_zero,
    standardHodgeComplexStructure_apply_one]
  ring

theorem standardSymplectic_hodge_positive (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < standardSymplecticOn ℝ v (standardHodgeComplexStructure v) := by
  rw [standardSymplecticOn_apply,
    standardHodgeComplexStructure_apply_zero,
    standardHodgeComplexStructure_apply_one]
  rw [show v 0 * v 0 - v 1 * -v 1 = (v 0) ^ 2 + (v 1) ^ 2 by ring]
  have hcoords : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    funext i
    fin_cases i <;> simp [h.1, h.2]
  rcases hcoords with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

/-- A polarized real Hodge structure of type `{(-1,0),(0,-1)}`. -/
structure PolarizedWeightMinusOneHodgeStructure
    (V : Type*) [AddCommGroup V] [Module ℝ V] where
  complexStructure : Module.End ℝ V
  form : LinearMap.BilinForm ℝ V
  hodgeType : IsWeightMinusOneHodgeComplexStructure complexStructure
  form_perfectAlternating : IsPerfectAlternating form
  form_invariant : ∀ v w,
    form (complexStructure v) (complexStructure w) = form v w
  positive : ∀ v, v ≠ 0 → 0 < form v (complexStructure v)

/-- The actual polarized Hodge structure carried by the standard modular
curve representation. -/
noncomputable def standardPolarizedHodgeStructure :
    PolarizedWeightMinusOneHodgeStructure (Fin 2 → ℝ) where
  complexStructure := standardHodgeComplexStructure
  form := standardSymplecticOn ℝ
  hodgeType := standardHodgeComplexStructure_isWeightMinusOne
  form_perfectAlternating := standardSymplecticOn_isPerfectAlternating ℝ
  form_invariant := standardSymplectic_hodge_invariant
  positive := standardSymplectic_hodge_positive

end ModularCurveShimura

end VasiuICM
