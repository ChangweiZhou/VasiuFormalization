import Mathlib.Data.Complex.Basic
import RequestProject.Vasiu.GL2AdjointGroup
import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Concrete.ReflexNumberField
import Mathlib.FieldTheory.Galois.Infinite

namespace VasiuICM
namespace ModularCurveCocharacter

/-- The modular-curve Hodge cocharacter `z ↦ diag(z,1)`, defined over `ℚ`. -/
noncomputable def linear :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup ℚ)
      GL2Adjoint.gl2 :=
  AffineGroupHopf.Hom.comp GL2SplitReductive.diagonalTorus
    (splitTorusFirstProj ℚ 1)

@[simp]
theorem linear_entry (i j : Fin 2) :
    linear (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) =
      if i = j then if i = 0 then LaurentPolynomial.T 1 else 1 else 0 := by
  change splitTorusFirstProj ℚ 1
    (GL2SplitReductive.diagonalTorus
      (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) = _
  rw [GL2SplitReductive.diagonalTorus_entry]
  fin_cases i <;> fin_cases j
  · change Coalgebra.counit (R := ℚ)
      ((1 : LaurentPolynomial ℚ) ⊗ₜ[ℚ] (1 : ℚ)) •
        (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) =
          (LaurentPolynomial.T 1 : LaurentPolynomial ℚ)
    simp
  · simp
  · simp
  · change Coalgebra.counit (R := ℚ)
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ⊗ₜ[ℚ] (1 : ℚ)) •
        (1 : LaurentPolynomial ℚ) = 1
    simp

/-- The adjoint Hodge cocharacter in the represented `PGL₂`. -/
noncomputable def adjoint :
    AffineGroupHopf.Hom (AffineGroupHopf.multiplicativeGroup ℚ)
      GL2Adjoint.pgl2 :=
  AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient linear

theorem adjoint_factorization :
    adjoint =
      AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient linear := rfl

/-! ## Comparison with the complexified Hodge morphism -/

/-- In the real basis used by complex multiplication, the complexified Hodge
cocharacter has this matrix. -/
noncomputable def complexifiedHodgeMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z + 1) / 2, Complex.I * (z - 1) / 2;
     -Complex.I * (z - 1) / 2, (z + 1) / 2]

/-- The rational representative `diag(z,1)` of the same cocharacter class. -/
def rationalMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, 0; 0, 1]

/-- Change of basis from the rational diagonal representative to the real
complex-multiplication basis. -/
def conjugator : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; -Complex.I, Complex.I]

noncomputable def conjugatorInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, Complex.I / 2; 1 / 2, -Complex.I / 2]

theorem conjugator_mul_inv : conjugator * conjugatorInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugator, conjugatorInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

theorem conjugator_inv_mul : conjugatorInv * conjugator = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugator, conjugatorInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-- The complexified modular-curve Hodge cocharacter is conjugate to the
`ℚ`-defined cocharacter `diag(z,1)`. -/
theorem complexifiedHodgeMatrix_isConjugate (z : ℂ) :
    conjugator * rationalMatrix z * conjugatorInv =
      complexifiedHodgeMatrix z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugator, rationalMatrix, conjugatorInv,
      complexifiedHodgeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-! ## Galois stabilizer and reflex field -/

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
