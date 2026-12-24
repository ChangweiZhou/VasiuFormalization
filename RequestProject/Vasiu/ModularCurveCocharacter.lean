import Mathlib.Data.Complex.Basic
import RequestProject.Vasiu.GL2AdjointGroup
import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Concrete.ReflexNumberField
import RequestProject.Vasiu.ModularCurveReflexField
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
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]
  · change Coalgebra.counit (R := ℚ)
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ⊗ₜ[ℚ] (1 : ℚ)) •
        (1 : LaurentPolynomial ℚ) = 1
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]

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
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, conjugator, conjugatorInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

theorem conjugator_inv_mul : conjugatorInv * conjugator = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, conjugator, conjugatorInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-- The complexified modular-curve Hodge cocharacter is conjugate to the
`ℚ`-defined cocharacter `diag(z,1)`. -/
theorem complexifiedHodgeMatrix_isConjugate (z : ℂ) :
    conjugator * rationalMatrix z * conjugatorInv =
      complexifiedHodgeMatrix z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, conjugator, rationalMatrix, conjugatorInv,
      complexifiedHodgeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-! ## Galois stabilizer and reflex field -/

-- `Qbar`, `AbsoluteGaloisGroup`, `rationalLaurentMatrix`, `galoisStabilizer`,
-- `reflexField` and `reflexField_eq_rat` live in
-- `RequestProject.Vasiu.ModularCurveReflexField`.

end ModularCurveCocharacter
end VasiuICM
