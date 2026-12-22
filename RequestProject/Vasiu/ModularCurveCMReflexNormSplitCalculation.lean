import Mathlib.Algebra.Algebra.Hom.Rat
import RequestProject.Vasiu.ModularCurveCMCocharacterDescent
import RequestProject.Vasiu.ModularCurveCMTorusSplitting

/-!
# The split cocharacter product in Vasiu section 2.7

Vasiu defines the reflex norm by restriction of scalars of the descended
cocharacter followed by the torus norm. For the standard Q(i) CM type, the
split calculation multiplies its two conjugate evaluations. This module
proves that product over every complex algebra, and identifies the universal
product with the existing represented CM-torus splitting on the entire
rational GL2 coordinate algebra.

The factors evaluate the actual cocharacter from CMCocharacterDescent, not
newly chosen matrices with assumed compatibility. The result retains both
split parameters: its eigen-coordinates are (u,v), not the scalar norm uv.
Identifying the restriction-of-scalars source over Q and constructing the
rational norm morphism remain separate obligations; no reciprocity theorem
is asserted here.
-/

namespace VasiuICM.CMReflexNorm
open CMCocharacterDescent
variable {A : Type*} [CommRing A] [Algebra ℂ A]
noncomputable section

def evaluate (u : Aˣ) : L →+* A :=
  (LaurentPolynomial.eval₂ (algebraMap ℂ A) u).comp complexCoefficients

def evaluateConjugate (u : Aˣ) : L →+* A :=
  (LaurentPolynomial.eval₂ ((algebraMap ℂ A).comp (starRingEnd ℂ)) u).comp
    complexCoefficients

theorem evaluate_x (u : Aˣ) :
    evaluate u x = algebraMap ℂ A (1/2) * ((u:A)+1) := by
  rw [evaluate, RingHom.comp_apply, complexCoefficients_x,
    DeligneComplexSplitting.splitX, map_mul, map_add, map_one,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp

theorem evaluate_y (u : Aˣ) :
    evaluate u y = -(algebraMap ℂ A (Complex.I/2)) * ((u:A)-1) := by
  rw [evaluate, RingHom.comp_apply, complexCoefficients_y,
    DeligneComplexSplitting.splitY, map_mul, map_sub, map_one,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp [neg_div]

theorem evaluateConjugate_x (u : Aˣ) :
    evaluateConjugate u x = algebraMap ℂ A (1/2) * ((u:A)+1) := by
  rw [evaluateConjugate, RingHom.comp_apply, complexCoefficients_x,
    DeligneComplexSplitting.splitX, map_mul, map_add, map_one,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp [RingHom.comp_apply, map_ofNat]

theorem evaluateConjugate_y (u : Aˣ) :
    evaluateConjugate u y = algebraMap ℂ A (Complex.I/2) * ((u:A)-1) := by
  rw [evaluateConjugate, RingHom.comp_apply, complexCoefficients_y,
    DeligneComplexSplitting.splitY, map_mul, map_sub, map_one,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp [RingHom.comp_apply, map_ofNat]

def firstFactor (u : Aˣ) : Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.map (evaluate u) matrixUnit

def conjugateFactor (u : Aˣ) : Matrix.GeneralLinearGroup (Fin 2) A :=
  Matrix.GeneralLinearGroup.map (evaluateConjugate u) matrixUnit

theorem firstFactor_entry (u : Aˣ) (i j : Fin 2) :
    firstFactor u i j = evaluate u (matrix i j) := by
  rw [firstFactor, Matrix.GeneralLinearGroup.map_apply]
  rfl

theorem conjugateFactor_entry (u : Aˣ) (i j : Fin 2) :
    conjugateFactor u i j = evaluateConjugate u (matrix i j) := by
  rw [conjugateFactor, Matrix.GeneralLinearGroup.map_apply]
  rfl

/-- The product of the two conjugate CM cocharacters, valid over arbitrary
complex algebras, including nonreduced ones. -/
theorem cocharacter_product_matrix (u v : Aˣ) :
    ((firstFactor u * conjugateFactor v).val : Matrix (Fin 2) (Fin 2) A) =
      !![algebraMap ℂ A (1/2)*((u:A)+(v:A)),
        algebraMap ℂ A (Complex.I/2)*((u:A)-(v:A));
        -(algebraMap ℂ A (Complex.I/2))*((u:A)-(v:A)),
        algebraMap ℂ A (1/2)*((u:A)+(v:A))] := by
  let h : A := algebraMap ℂ A (1/2)
  let j : A := algebraMap ℂ A (Complex.I/2)
  have hh : algebraMap ℂ A (2⁻¹) = h := by simp only [h, one_div]
  have hhalf : 2*h=1 := by
    change 2 * algebraMap ℂ A (1/2) = 1
    rw [show (2:A)=algebraMap ℂ A (2:ℂ) from (map_ofNat (algebraMap ℂ A) 2).symm, ← map_mul]
    norm_num
  have hsquare : j^2+h^2=0 := by
    change (algebraMap ℂ A (Complex.I/2))^2+(algebraMap ℂ A (1/2))^2=0
    rw [← map_pow, ← map_pow, ← map_add]
    have he : (Complex.I/2)^2+(1/2:ℂ)^2=0 := by
      rw [div_pow, Complex.I_sq]
      norm_num
    rw [he,map_zero]
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two,
      firstFactor_entry, conjugateFactor_entry, matrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_neg, evaluate_x, evaluate_y,
      evaluateConjugate_x, evaluateConjugate_y]
  all_goals rw [hh]
  · linear_combination (((u:A)*(v:A)-(u:A)-(v:A)+1))*hsquare +
      (h*((u:A)+(v:A)))*hhalf
  · linear_combination (j*((u:A)-(v:A)))*hhalf
  · linear_combination (-j*((u:A)-(v:A)))*hhalf
  · linear_combination (((u:A)*(v:A)-(u:A)-(v:A)+1))*hsquare +
      (h*((u:A)+(v:A)))*hhalf


open scoped TensorProduct
theorem descendedRationalPullback_entry (i j : Fin 2) :
    descendedRationalPullback (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) =
      matrix i j := by
  exact descendedCocharacter_entry i j

section ActualCocharacter
variable [Algebra ℚ A]
theorem firstFactor_from_descendedCocharacter (u : Aˣ) :
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ (firstFactor u) =
      (evaluate u).toRatAlgHom.comp descendedRationalPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [GeneralLinearCoordinate.pointOfMatrix_entry, AlgHom.comp_apply]
  change evaluate u (matrix i j) = evaluate u (descendedRationalPullback _)
  exact congrArg (evaluate u) (descendedRationalPullback_entry i j).symm

theorem conjugateFactor_from_descendedCocharacter (u : Aˣ) :
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ (conjugateFactor u) =
      (evaluateConjugate u).toRatAlgHom.comp descendedRationalPullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [GeneralLinearCoordinate.pointOfMatrix_entry, AlgHom.comp_apply]
  change evaluateConjugate u (matrix i j) = evaluateConjugate u (descendedRationalPullback _)
  exact congrArg (evaluateConjugate u) (descendedRationalPullback_entry i j).symm
end ActualCocharacter

def universalU : CMDirectTorusSplit.Sˣ :=
  (show IsUnit CMDirectTorusSplit.U from
    GL2SplitReductive.torusCharacter_isUnit 2 GL2SplitReductive.firstWeight).unit
def universalV : CMDirectTorusSplit.Sˣ :=
  (show IsUnit CMDirectTorusSplit.V from
    GL2SplitReductive.torusCharacter_isUnit 2 GL2SplitReductive.secondWeight).unit
theorem universalU_val : (universalU : CMDirectTorusSplit.S) = CMDirectTorusSplit.U :=
  IsUnit.unit_spec _
theorem universalV_val : (universalV : CMDirectTorusSplit.S) = CMDirectTorusSplit.V :=
  IsUnit.unit_spec _

theorem universal_cocharacter_product :
    firstFactor universalU * conjugateFactor universalV =
      CMDirectTorusSplit.splitMatrixUnit := by
  apply Units.ext
  rw [cocharacter_product_matrix, universalU_val, universalV_val]
  change _ = CMDirectTorusSplit.splitMatrix
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [CMDirectTorusSplit.splitMatrix]

local instance : Algebra ℚ CMDirectTorusSplit.S :=
  ((algebraMap ℂ CMDirectTorusSplit.S).comp (algebraMap ℚ ℂ)).toAlgebra
local instance : Algebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ) :=
  ((algebraMap ℂ (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ)).comp
    (algebraMap ℚ ℂ)).toAlgebra
local instance : IsScalarTower ℚ ℂ CMDirectTorusSplit.S :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower ℚ ℂ (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Equality on the whole rational coordinate algebra at the universal split
point. This is the split product calculation, not rational descent of the norm. -/
theorem universal_product_pullback :
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ
        (firstFactor universalU * conjugateFactor universalV) =
      (CMDirectTorusSplit.ambientToSplit.restrictScalars ℚ).comp
        (GeneralLinearCoordinate.coordinateMap (Fin 2) ℚ ℂ) := by
  rw [universal_cocharacter_product]
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [GeneralLinearCoordinate.pointOfMatrix_entry, AlgHom.comp_apply,
    GeneralLinearCoordinate.coordinateMap_entry]
  exact (CMDirectTorusSplit.ambientToSplit_entry i j).symm

end
end VasiuICM.CMReflexNorm


