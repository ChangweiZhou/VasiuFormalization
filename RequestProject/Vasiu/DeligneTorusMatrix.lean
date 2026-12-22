import RequestProject.Concrete.GeneralLinearHopf
import Mathlib.Data.Complex.Basic

/-!
# The complex-multiplication matrix model of the Deligne torus

This is the first concrete layer of
`Res_{C/R} G_m`.  Multiplication by `z = a + bi` on the real basis `(1, i)`
is the matrix `[[a, -b], [b, a]]`, whose determinant is `a^2 + b^2`.
Consequently complex units embed faithfully in the real points of the already
represented group `GL_2`.  The subsequent R1A coordinate construction will
identify the closed subgroup cut out by this matrix shape.
-/

namespace VasiuICM

open scoped Matrix

/-- The real matrix of multiplication by a complex number in the basis
`(1, i)`. -/
def complexMultiplicationMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re, -z.im; z.im, z.re]

@[simp] theorem complexMultiplicationMatrix_apply_zero_zero (z : ℂ) :
    complexMultiplicationMatrix z 0 0 = z.re := rfl

/-- The determinant of the complex-multiplication matrix is the complex
norm-square. -/
theorem complexMultiplicationMatrix_det (z : ℂ) :
    (complexMultiplicationMatrix z).det = Complex.normSq z := by
  rw [Matrix.det_fin_two]
  simp [complexMultiplicationMatrix, Complex.normSq]

@[simp] theorem complexMultiplicationMatrix_one :
    complexMultiplicationMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMultiplicationMatrix]

/-- Complex multiplication is ordinary multiplication of the associated real
matrices. -/
theorem complexMultiplicationMatrix_mul (z w : ℂ) :
    complexMultiplicationMatrix (z * w) =
      complexMultiplicationMatrix z * complexMultiplicationMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMultiplicationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Complex units act by invertible real multiplication matrices. -/
noncomputable def complexUnitsToGL2 :
    ℂˣ →* Matrix.GeneralLinearGroup (Fin 2) ℝ where
  toFun z := Matrix.GeneralLinearGroup.mk''
    (complexMultiplicationMatrix z)
    (by
      rw [complexMultiplicationMatrix_det]
      exact isUnit_iff_ne_zero.mpr
        (Complex.normSq_pos.mpr z.ne_zero).ne')
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change complexMultiplicationMatrix 1 i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [complexMultiplicationMatrix_one]
  map_mul' z w := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change complexMultiplicationMatrix (z * w) i j =
      (complexMultiplicationMatrix z * complexMultiplicationMatrix w) i j
    rw [complexMultiplicationMatrix_mul]

/-- The complex-unit matrix representation is faithful. -/
theorem complexUnitsToGL2_injective : Function.Injective complexUnitsToGL2 := by
  intro z w h
  apply Units.ext
  apply Complex.ext
  · have h00 := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ =>
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simpa [complexUnitsToGL2, complexMultiplicationMatrix] using! h00
  · have h10 := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ =>
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h
    simpa [complexUnitsToGL2, complexMultiplicationMatrix] using! h10

/-- The image consists exactly of invertible real matrices having the
complex-multiplication shape. -/
theorem mem_range_complexUnitsToGL2_iff_matrix_shape
    (M : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    M ∈ Set.range complexUnitsToGL2 ↔
      M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simp [complexUnitsToGL2, complexMultiplicationMatrix]
  · rintro ⟨hdiag, hoff⟩
    let z : ℂ := ⟨M 0 0, M 1 0⟩
    have hz : z ≠ 0 := by
      intro hz0
      have ha : M 0 0 = 0 := by
        have h := congrArg Complex.re hz0
        simpa [z] using! h
      have hb : M 1 0 = 0 := by
        have h := congrArg Complex.im hz0
        simpa [z] using! h
      have hdet : Matrix.det (M : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 :=
        isUnit_iff_ne_zero.mp (Matrix.GeneralLinearGroup.det M).isUnit
      apply hdet
      rw [Matrix.det_fin_two, ← hdiag, hoff]
      simp [ha, hb]
    let u : ℂˣ := Units.mk0 z hz
    refine ⟨u, ?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [complexUnitsToGL2, complexMultiplicationMatrix, u, z, hdiag, hoff]

/-- The faithful complex-unit action as actual points of the represented
affine group `GL_2/R`. -/
noncomputable def complexUnitsToRepresentedGL2RealPoints :
    ℂˣ →* (GeneralLinearCoordinate.affineGroup (Fin 2) ℝ).Points ℝ :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℝ).symm.toMonoidHom.comp complexUnitsToGL2

/-- The represented real-point image is exactly the same matrix-shape
locus. -/
theorem mem_range_complexUnitsToRepresentedGL2RealPoints_iff_matrix_shape
    (g : (GeneralLinearCoordinate.affineGroup (Fin 2) ℝ).Points ℝ) :
    g ∈ Set.range complexUnitsToRepresentedGL2RealPoints ↔
      let M := GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℝ g
      M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    simpa [complexUnitsToRepresentedGL2RealPoints] using!
      (mem_range_complexUnitsToGL2_iff_matrix_shape
        (complexUnitsToGL2 z)).mp ⟨z, rfl⟩
  · intro h
    have hr := (mem_range_complexUnitsToGL2_iff_matrix_shape
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ g)).mpr h
    rcases hr with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℝ).injective
    simpa [complexUnitsToRepresentedGL2RealPoints] using! hz

theorem complexUnitsToRepresentedGL2RealPoints_injective :
    Function.Injective complexUnitsToRepresentedGL2RealPoints :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℝ).symm.injective.comp complexUnitsToGL2_injective

/-- The complex unit `i`. -/
noncomputable def complexImaginaryUnit : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

theorem complexImaginaryUnit_ne_one : complexImaginaryUnit ≠ 1 := by
  intro h
  have him := congrArg (fun z : ℂˣ => (z : ℂ).im) h
  norm_num [complexImaginaryUnit] at him

/-- The matrix model has a concrete nonidentity represented real point. -/
theorem representedGL2RealPoints_contains_nontrivial_complexUnit :
    complexUnitsToRepresentedGL2RealPoints complexImaginaryUnit ≠ 1 := by
  intro h
  apply complexImaginaryUnit_ne_one
  exact complexUnitsToRepresentedGL2RealPoints_injective
    (h.trans (map_one complexUnitsToRepresentedGL2RealPoints).symm)

end VasiuICM
