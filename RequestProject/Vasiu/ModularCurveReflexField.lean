import RequestProject.Concrete.ReflexNumberField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace VasiuICM
namespace ModularCurveCocharacter

abbrev Qbar := AlgebraicClosure ℚ

abbrev AbsoluteGaloisGroup := Qbar ≃ₐ[ℚ] Qbar

theorem galois_smul_T (σ : AbsoluteGaloisGroup) (n : ℤ) :
    σ • (LaurentPolynomial.T n : LaurentPolynomial Qbar) =
      LaurentPolynomial.T n := by
  change σ • AddMonoidAlgebra.single n (1 : Qbar) =
    AddMonoidAlgebra.single n (1 : Qbar)
  rw [AddMonoidAlgebra.smul_single]
  simp

theorem galois_smul_one (σ : AbsoluteGaloisGroup) :
    σ • (1 : LaurentPolynomial Qbar) = 1 := by
  change σ • AddMonoidAlgebra.single (0 : ℤ) (1 : Qbar) =
    AddMonoidAlgebra.single (0 : ℤ) (1 : Qbar)
  rw [AddMonoidAlgebra.smul_single]
  simp

/-- Laurent-coordinate matrix of the rational representative of the Hodge
cocharacter after scalar extension to `Qbar`. -/
noncomputable def rationalLaurentMatrix :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial Qbar) :=
  !![LaurentPolynomial.T 1, 0; 0, 1]

/-- The actual absolute-Galois stabilizer of the rational representative. -/
noncomputable def galoisStabilizer : Subgroup AbsoluteGaloisGroup :=
  MulAction.stabilizer AbsoluteGaloisGroup rationalLaurentMatrix

theorem galoisStabilizer_eq_top : galoisStabilizer = ⊤ := by
  apply top_unique
  intro σ _
  change σ • rationalLaurentMatrix = rationalLaurentMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rationalLaurentMatrix, galois_smul_T, galois_smul_one]

/-- Vasiu's stabilizer-field definition of the reflex field, specialized to
the actual modular-curve Hodge cocharacter. -/
noncomputable def reflexField : ReflexNumberField where
  field := IntermediateField.fixedField galoisStabilizer
  finiteDimensional := by
    rw [galoisStabilizer_eq_top, InfiniteGalois.fixedField_bot]
    infer_instance

/-- The modular-curve reflex field is `ℚ`: the Hodge-cocharacter conjugacy
class has a representative defined over `ℚ`, so its Galois stabilizer is the
whole absolute Galois group. -/
theorem reflexField_eq_rat : reflexField = ReflexNumberField.rat := by
  apply ReflexNumberField.ext
  change IntermediateField.fixedField galoisStabilizer = ⊥
  rw [galoisStabilizer_eq_top, InfiniteGalois.fixedField_bot]

end ModularCurveCocharacter
end VasiuICM
