import RequestProject.Vasiu.StandardModularPGL2IntegralModel
import RequestProject.Vasiu.GL2SplitReductive

/-!
# Split reductivity of the standard integral PGL₂ model

The scheme-theoretic adjoint image of `GL₂` over `Z_(p)` admits its explicit
rank-one split torus and the two opposite root subgroups.  Generation is proved
by pulling a closed subgroup back along the injective adjoint quotient
coordinate map and applying the constructed `GL₂` big-cell theorem.  The
full diagonal torus descends through the ratio character `(a, b) ↦ a / b`.
-/

namespace VasiuICM
namespace StandardModularPGL2SplitReductive

open scoped TensorProduct Matrix
open GL2AdjointBase

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 800000

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp
local notation "GL2" => GeneralLinearCoordinate.affineGroup (Fin 2) O
local notation "PGL2" => GL2AdjointIntegralModel.integralPGL2 p hp
local notation "Q" => GL2AdjointIntegralModel.integralAdjointQuotient p hp

noncomputable local instance : HopfAlgebra O
    (GeneralLinearCoordinate.Coordinate (Fin 2) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) O

noncomputable local instance : HopfAlgebra O
    (GeneralLinearCoordinate.Coordinate (Fin 3) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) O

noncomputable def upperRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup O) PGL2 :=
  AffineGroupHopf.Hom.comp Q
    (GL2SplitReductive.upperRoot (R := O))

noncomputable def lowerRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup O) PGL2 :=
  AffineGroupHopf.Hom.comp Q
    (GL2SplitReductive.lowerRoot (R := O))

noncomputable def gl2UpperAlgHom :
    GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] Polynomial O :=
  (GL2SplitReductive.upperRoot (R := O)).toSchemeHom

noncomputable def gl2LowerAlgHom :
    GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] Polynomial O :=
  (GL2SplitReductive.lowerRoot (R := O)).toSchemeHom

theorem map_universalMatrix_upper :
    Matrix.GeneralLinearGroup.map
        (gl2UpperAlgHom p hp).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O) =
      GL2SplitReductive.upperUnipotentMatrixUnit (R := O) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change (GL2SplitReductive.upperRoot (R := O)).toSchemeHom
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    GL2SplitReductive.upperUnipotentMatrix i j
  rw [GL2SplitReductive.upperRoot_toSchemeHom_entry]
  fin_cases i <;> fin_cases j <;>
    rfl

noncomputable def upperInverseMatrix :
    Matrix (Fin 2) (Fin 2) (Polynomial O) :=
  !![1, -Polynomial.X; 0, 1]

noncomputable def upperInverseUnit :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial O) :=
  Matrix.GeneralLinearGroup.mk'' (upperInverseMatrix p hp) (by
    rw [Matrix.det_fin_two]
    simp [upperInverseMatrix])

theorem upper_mul_inverseUnit :
    GL2SplitReductive.upperUnipotentMatrixUnit (R := O) *
      upperInverseUnit p hp = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2SplitReductive.upperUnipotentMatrixUnit,
      GL2SplitReductive.upperUnipotentMatrix, upperInverseUnit,
      upperInverseMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_inv_eq :
    (GL2SplitReductive.upperUnipotentMatrixUnit (R := O))⁻¹ =
      upperInverseUnit p hp := by
  apply mul_left_cancel
    (a := GL2SplitReductive.upperUnipotentMatrixUnit (R := O))
  simpa using! (upper_mul_inverseUnit p hp).symm

noncomputable def basisF : Matrix (Fin 2) (Fin 2) (Polynomial O) :=
  !![0, 0; 1, 0]

noncomputable def basisFSl2 : GL2Adjoint.sl2 (Polynomial O) :=
  ⟨basisF p hp, by
    change Matrix.trace (basisF p hp) = 0
    simp [basisF, Matrix.trace_fin_two]⟩

theorem symm_single_two :
    (GL2Adjoint.sl2CoordLinearEquiv (Polynomial O)).symm
        (Pi.single 2 1) = basisFSl2 p hp := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, basisFSl2, basisF, Pi.single]

theorem upper_representation_02 :
    GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.upperUnipotentMatrixUnit (R := O)) 0 2 =
      Polynomial.X := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  rw [symm_single_two p hp]
  change (GL2Adjoint.conjugate
      (GL2SplitReductive.upperUnipotentMatrixUnit (R := O))
      (basisFSl2 p hp)).1 0 0 = Polynomial.X
  change
    (((GL2SplitReductive.upperUnipotentMatrixUnit (R := O) :
        Matrix (Fin 2) (Fin 2) (Polynomial O)) *
      basisF p hp *
      (((GL2SplitReductive.upperUnipotentMatrixUnit (R := O))⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) (Polynomial O)) :
          Matrix (Fin 2) (Fin 2) (Polynomial O))) 0 0) = Polynomial.X
  rw [upper_inv_eq p hp]
  change
    ((GL2SplitReductive.upperUnipotentMatrix (R := O) * basisF p hp *
      upperInverseMatrix p hp) 0 0) = Polynomial.X
  simp [GL2SplitReductive.upperUnipotentMatrix, basisF, upperInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem map_universalAdjoint_upper :
    Matrix.GeneralLinearGroup.map
        (gl2UpperAlgHom p hp).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.upperUnipotentMatrixUnit (R := O)) := by
  calc
    Matrix.GeneralLinearGroup.map
        (gl2UpperAlgHom p hp).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation (Polynomial O)
        (Matrix.GeneralLinearGroup.map
          (gl2UpperAlgHom p hp).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_upper]

theorem upperRoot_generator :
    upperRoot p hp
        ((GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 0 2)) =
      Polynomial.X := by
  change GL2SplitReductive.upperRoot (R := O)
      (adjointBialgHom O
        (GeneralLinearCoordinate.entry (Fin 3) O 0 2)) = Polynomial.X
  rw [show adjointBialgHom O
      (GeneralLinearCoordinate.entry (Fin 3) O 0 2) =
        universalAdjointMatrix O 0 2 from coordinatePullback_entry O 0 2]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) (Polynomial O) => M 0 2)
    (map_universalAdjoint_upper p hp)
  change gl2UpperAlgHom p hp (universalAdjointMatrix O 0 2) =
    GL2Adjoint.representation (Polynomial O)
      GL2SplitReductive.upperUnipotentMatrixUnit 0 2 at h
  change gl2UpperAlgHom p hp (universalAdjointMatrix O 0 2) =
    Polynomial.X
  rw [h]
  exact upper_representation_02 p hp

theorem map_universalMatrix_lower :
    Matrix.GeneralLinearGroup.map
        (gl2LowerAlgHom p hp).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O) =
      GL2SplitReductive.lowerUnipotentMatrixUnit (R := O) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change (GL2SplitReductive.lowerRoot (R := O)).toSchemeHom
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    GL2SplitReductive.lowerUnipotentMatrix i j
  rw [GL2SplitReductive.lowerRoot_toSchemeHom_entry]
  fin_cases i <;> fin_cases j <;>
    rfl

noncomputable def lowerInverseMatrix :
    Matrix (Fin 2) (Fin 2) (Polynomial O) :=
  !![1, 0; -Polynomial.X, 1]

noncomputable def lowerInverseUnit :
    Matrix.GeneralLinearGroup (Fin 2) (Polynomial O) :=
  Matrix.GeneralLinearGroup.mk'' (lowerInverseMatrix p hp) (by
    rw [Matrix.det_fin_two]
    simp [lowerInverseMatrix])

theorem lower_mul_inverseUnit :
    GL2SplitReductive.lowerUnipotentMatrixUnit (R := O) *
      lowerInverseUnit p hp = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2SplitReductive.lowerUnipotentMatrixUnit,
      GL2SplitReductive.lowerUnipotentMatrix, lowerInverseUnit,
      lowerInverseMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_inv_eq :
    (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))⁻¹ =
      lowerInverseUnit p hp := by
  apply mul_left_cancel
    (a := GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))
  simpa using! (lower_mul_inverseUnit p hp).symm

noncomputable def basisE : Matrix (Fin 2) (Fin 2) (Polynomial O) :=
  !![0, 1; 0, 0]

noncomputable def basisESl2 : GL2Adjoint.sl2 (Polynomial O) :=
  ⟨basisE p hp, by
    change Matrix.trace (basisE p hp) = 0
    simp [basisE, Matrix.trace_fin_two]⟩

theorem symm_single_one :
    (GL2Adjoint.sl2CoordLinearEquiv (Polynomial O)).symm
        (Pi.single 1 1) = basisESl2 p hp := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, basisESl2, basisE, Pi.single]

theorem lower_representation_01 :
    GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O)) 0 1 =
      -Polynomial.X := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  rw [symm_single_one p hp]
  change (GL2Adjoint.conjugate
      (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))
      (basisESl2 p hp)).1 0 0 = -Polynomial.X
  change
    (((GL2SplitReductive.lowerUnipotentMatrixUnit (R := O) :
        Matrix (Fin 2) (Fin 2) (Polynomial O)) *
      basisE p hp *
      (((GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) (Polynomial O)) :
          Matrix (Fin 2) (Fin 2) (Polynomial O))) 0 0) = -Polynomial.X
  rw [lower_inv_eq p hp]
  change
    ((GL2SplitReductive.lowerUnipotentMatrix (R := O) * basisE p hp *
      lowerInverseMatrix p hp) 0 0) = -Polynomial.X
  simp [GL2SplitReductive.lowerUnipotentMatrix, basisE, lowerInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem map_universalAdjoint_lower :
    Matrix.GeneralLinearGroup.map
        (gl2LowerAlgHom p hp).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O)) := by
  calc
    Matrix.GeneralLinearGroup.map
        (gl2LowerAlgHom p hp).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation (Polynomial O)
        (Matrix.GeneralLinearGroup.map
          (gl2LowerAlgHom p hp).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_lower]

theorem lowerRoot_mk_generator :
    lowerRoot p hp
        ((GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 0 1)) =
      -Polynomial.X := by
  change GL2SplitReductive.lowerRoot (R := O)
      (adjointBialgHom O
        (GeneralLinearCoordinate.entry (Fin 3) O 0 1)) = -Polynomial.X
  rw [show adjointBialgHom O
      (GeneralLinearCoordinate.entry (Fin 3) O 0 1) =
        universalAdjointMatrix O 0 1 from coordinatePullback_entry O 0 1]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) (Polynomial O) => M 0 1)
    (map_universalAdjoint_lower p hp)
  change gl2LowerAlgHom p hp (universalAdjointMatrix O 0 1) =
    GL2Adjoint.representation (Polynomial O)
      (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O)) 0 1 at h
  change gl2LowerAlgHom p hp (universalAdjointMatrix O 0 1) =
    -Polynomial.X
  rw [h]
  exact lower_representation_01 p hp

theorem lowerRoot_generator :
    lowerRoot p hp
        (-((GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 0 1))) =
      Polynomial.X := by
  rw [map_neg, lowerRoot_mk_generator, neg_neg]

theorem upperRoot_surjective :
    Function.Surjective (upperRoot p hp) := by
  intro f
  let x := (GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
    (GeneralLinearCoordinate.entry (Fin 3) O 0 2)
  refine ⟨Polynomial.aeval x f, ?_⟩
  have hx : upperRoot p hp x = Polynomial.X := by
    dsimp [x]
    exact upperRoot_generator p hp
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom (upperRoot p hp).toSchemeHom x) f
  change Polynomial.aeval (upperRoot p hp x) f =
    upperRoot p hp (Polynomial.aeval x f) at h
  rw [hx] at h
  exact h.symm.trans (Polynomial.aeval_X_left_apply f)

theorem lowerRoot_surjective :
    Function.Surjective (lowerRoot p hp) := by
  intro f
  let x := -((GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
    (GeneralLinearCoordinate.entry (Fin 3) O 0 1))
  refine ⟨Polynomial.aeval x f, ?_⟩
  have hx : lowerRoot p hp x = Polynomial.X := by
    dsimp [x]
    exact lowerRoot_generator p hp
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom (lowerRoot p hp).toSchemeHom x) f
  change Polynomial.aeval (lowerRoot p hp x) f =
    lowerRoot p hp (Polynomial.aeval x f) at h
  rw [hx] at h
  exact h.symm.trans (Polynomial.aeval_X_left_apply f)

local notation "T1" => splitTorus O 1
local notation "T2" => splitTorus O 2

def unitWeight : Fin 1 → ℤ := fun _ => 1

noncomputable def firstAxis : AffineGroupHopf.Hom T1 T2 :=
  (splitTorusOneEquiv O).symm.toBialgHom.comp
    (splitTorusFirstProj O 1)

noncomputable def oneAxisDiagonal : AffineGroupHopf.Hom T1 GL2 :=
  AffineGroupHopf.Hom.comp
    (GL2SplitReductive.diagonalTorus (R := O))
    (firstAxis p hp)

noncomputable def torusEmb : AffineGroupHopf.Hom T1 PGL2 :=
  AffineGroupHopf.Hom.comp Q (oneAxisDiagonal p hp)

theorem splitTorusOneEquiv_symm_T (n : ℤ) :
    (splitTorusOneEquiv O).symm
        (LaurentPolynomial.T n) =
      (LaurentPolynomial.T n : LaurentPolynomial O) ⊗ₜ[O] (1 : O) := by
  apply (splitTorusOneEquiv O).injective
  change (splitTorusOneEquiv O)
      ((splitTorusOneEquiv O).symm (LaurentPolynomial.T n)) =
    (splitTorusOneEquiv O)
      ((LaurentPolynomial.T n : LaurentPolynomial O) ⊗ₜ[O] (1 : O))
  rw [BialgEquiv.apply_symm_apply]
  simpa using!
    (splitTorusOneEquiv_tmul O
      (LaurentPolynomial.T n : LaurentPolynomial O) (1 : O)).symm

theorem firstAxis_firstCharacter :
    firstAxis p hp
        (torusCharacter O 2 GL2SplitReductive.firstWeight) =
      torusCharacter O 1 unitWeight := by
  change (splitTorusOneEquiv O).symm
      (splitTorusFirstProj O 1
        ((LaurentPolynomial.T 1 : LaurentPolynomial O) ⊗ₜ[O]
          ((LaurentPolynomial.T 0 : LaurentPolynomial O) ⊗ₜ[O]
            (1 : O)))) =
    (LaurentPolynomial.T 1 : LaurentPolynomial O) ⊗ₜ[O] (1 : O)
  rw [splitTorusFirstProj_tmul]
  simp
  exact splitTorusOneEquiv_symm_T p hp 1

theorem firstAxis_secondCharacter :
    firstAxis p hp
        (torusCharacter O 2 GL2SplitReductive.secondWeight) = 1 := by
  change (splitTorusOneEquiv O).symm
      (splitTorusFirstProj O 1
        ((LaurentPolynomial.T 0 : LaurentPolynomial O) ⊗ₜ[O]
          ((LaurentPolynomial.T 1 : LaurentPolynomial O) ⊗ₜ[O]
            (1 : O)))) = 1
  rw [splitTorusFirstProj_tmul]
  simp
  all_goals first | exact map_one (splitTorusOneEquiv O).symm | skip

@[simp]
theorem oneAxisDiagonal_entry (i j : Fin 2) :
    oneAxisDiagonal p hp
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      if i = j then
        if i = 0 then torusCharacter O 1 unitWeight else 1
      else 0 := by
  change firstAxis p hp
    (GL2SplitReductive.diagonalTorus
      (GeneralLinearCoordinate.entry (Fin 2) O i j)) = _
  rw [GL2SplitReductive.diagonalTorus_entry]
  split_ifs with hij hi
  · exact firstAxis_firstCharacter p hp
  · exact firstAxis_secondCharacter p hp
  · try simp
    all_goals (repeat erw [map_zero])
    all_goals try rfl

abbrev TorusCoord := (splitTorus O 1).Coord

local notation "TC" => TorusCoord p hp

noncomputable def oneAxisAlgHom :
    GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] TC :=
  (oneAxisDiagonal p hp).toSchemeHom

noncomputable def oneAxisMatrix : Matrix (Fin 2) (Fin 2) TC :=
  !![torusCharacter O 1 unitWeight, 0; 0, 1]

theorem oneAxisMatrix_det :
    Matrix.det (oneAxisMatrix p hp) = torusCharacter O 1 unitWeight := by
  rw [Matrix.det_fin_two]
  change torusCharacter O 1 unitWeight * 1 - 0 * 0 =
    torusCharacter O 1 unitWeight
  ring

noncomputable def firstAxisAlgHom :
    (splitTorus O 2).Coord →ₐ[O] TC :=
  (firstAxis p hp).toSchemeHom

noncomputable def oneAxisMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) TC :=
  Matrix.GeneralLinearGroup.map (firstAxisAlgHom p hp).toRingHom
    (GL2SplitReductive.diagonalMatrixUnit (R := O))

@[simp]
theorem oneAxisMatrixUnit_entry (i j : Fin 2) :
    (oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) i j =
      oneAxisMatrix p hp i j := by
  rw [oneAxisMatrixUnit, Matrix.GeneralLinearGroup.map_apply]
  change firstAxis p hp (GL2SplitReductive.diagonalMatrix i j) =
    oneAxisMatrix p hp i j
  fin_cases i <;> fin_cases j
  · exact firstAxis_firstCharacter p hp
  · try simp [GL2SplitReductive.diagonalMatrix, oneAxisMatrix]
    all_goals (repeat erw [map_zero])
    all_goals try rfl
  · try simp [GL2SplitReductive.diagonalMatrix, oneAxisMatrix]
    all_goals (repeat erw [map_zero])
    all_goals try rfl
  · exact firstAxis_secondCharacter p hp

theorem map_universalMatrix_oneAxis :
    Matrix.GeneralLinearGroup.map
        (oneAxisAlgHom p hp).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O) =
      oneAxisMatrixUnit p hp := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply,
    oneAxisMatrixUnit_entry]
  change oneAxisDiagonal p hp
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    oneAxisMatrix p hp i j
  rw [oneAxisDiagonal_entry]
  fin_cases i <;> fin_cases j <;>
    rfl

noncomputable def oneAxisInverseMatrix : Matrix (Fin 2) (Fin 2) TC :=
  !![torusCharacter O 1 (-unitWeight), 0; 0, 1]

theorem oneAxis_inv_entry_11 :
    (((oneAxisMatrixUnit p hp)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 1 1 = 1 := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 1 1)
    (mul_inv_cancel (oneAxisMatrixUnit p hp))
  change
    (((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit p hp)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 1 1) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 1 1 at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h

theorem oneAxis_inv_entry_00 :
    (((oneAxisMatrixUnit p hp)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 0 0 =
      torusCharacter O 1 (-unitWeight) := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 0 0)
    (mul_inv_cancel (oneAxisMatrixUnit p hp))
  change
    (((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit p hp)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 0 0) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 0 0 at h
  have hmul : torusCharacter O 1 unitWeight *
      (((oneAxisMatrixUnit p hp)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC) 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h
  apply (GL2SplitReductive.torusCharacter_isUnit
    (R := O) 1 unitWeight).mul_left_cancel
  calc
    torusCharacter O 1 unitWeight *
        (((oneAxisMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) 0 0 = 1 := hmul
    _ = torusCharacter O 1 unitWeight *
        torusCharacter O 1 (-unitWeight) := by
      rw [mul_comm]
      exact (GL2SplitReductive.torusCharacter_neg_mul
        (R := O) 1 unitWeight).symm

theorem oneAxis_matrix_inv_entry_11 :
    ((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC)⁻¹) 1 1 = 1 := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_11 p hp)

theorem oneAxis_matrix_inv_entry_00 :
    ((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC)⁻¹) 0 0 =
      torusCharacter O 1 (-unitWeight) := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_00 p hp)

theorem oneAxis_inv_entry_01 :
    (((oneAxisMatrixUnit p hp)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 0 1 = 0 := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 0 1)
    (mul_inv_cancel (oneAxisMatrixUnit p hp))
  change
    (((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit p hp)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 0 1) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 0 1 at h
  have hmul : torusCharacter O 1 unitWeight *
      (((oneAxisMatrixUnit p hp)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC) 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h
  apply (GL2SplitReductive.torusCharacter_isUnit
    (R := O) 1 unitWeight).mul_left_cancel
  simpa using! hmul

theorem oneAxis_inv_entry_10 :
    (((oneAxisMatrixUnit p hp)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 1 0 = 0 := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 1 0)
    (mul_inv_cancel (oneAxisMatrixUnit p hp))
  change
    (((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit p hp)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 1 0) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 1 0 at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h

theorem oneAxis_matrix_inv_entry_01 :
    ((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC)⁻¹) 0 1 = 0 := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_01 p hp)

theorem oneAxis_matrix_inv_entry_10 :
    ((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC)⁻¹) 1 0 = 0 := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_10 p hp)

noncomputable def torusBasisE : Matrix (Fin 2) (Fin 2) TC :=
  !![0, 1; 0, 0]

noncomputable def torusBasisESl2 : GL2Adjoint.sl2 TC :=
  ⟨torusBasisE p hp, by
    change Matrix.trace (torusBasisE p hp) = 0
    simp [torusBasisE, Matrix.trace_fin_two]⟩

theorem torus_symm_single_one :
    (GL2Adjoint.sl2CoordLinearEquiv TC).symm
        (Pi.single 1 1) = torusBasisESl2 p hp := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisESl2,
      torusBasisE, Pi.single]

noncomputable def torusBasisF : Matrix (Fin 2) (Fin 2) TC :=
  !![0, 0; 1, 0]

noncomputable def torusBasisFSl2 : GL2Adjoint.sl2 TC :=
  ⟨torusBasisF p hp, by
    change Matrix.trace (torusBasisF p hp) = 0
    simp [torusBasisF, Matrix.trace_fin_two]⟩

theorem torus_symm_single_two :
    (GL2Adjoint.sl2CoordLinearEquiv TC).symm
        (Pi.single 2 1) = torusBasisFSl2 p hp := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisFSl2,
      torusBasisF, Pi.single]

noncomputable def torusBasisH : Matrix (Fin 2) (Fin 2) TC :=
  !![1, 0; 0, -1]

noncomputable def torusBasisHSl2 : GL2Adjoint.sl2 TC :=
  ⟨torusBasisH p hp, by
    change Matrix.trace (torusBasisH p hp) = 0
    simp [torusBasisH, Matrix.trace_fin_two]⟩

theorem torus_symm_single_zero :
    (GL2Adjoint.sl2CoordLinearEquiv TC).symm
        (Pi.single 0 1) = torusBasisHSl2 p hp := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisHSl2,
      torusBasisH, Pi.single]

theorem unitCharacter_mul_negative :
    torusCharacter O 1 unitWeight * torusCharacter O 1 (-unitWeight) = 1 := by
  rw [mul_comm]
  exact GL2SplitReductive.torusCharacter_neg_mul
    (R := O) 1 unitWeight

theorem oneAxis_conjugate_H :
    GL2Adjoint.conjugate (oneAxisMatrixUnit p hp) (torusBasisHSl2 p hp) =
      torusBasisHSl2 p hp := by
  apply Subtype.ext
  change
    (oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
        torusBasisH p hp *
        (((oneAxisMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) =
      torusBasisH p hp
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisH]
  all_goals first
    | rw [oneAxis_matrix_inv_entry_00]
    | rw [oneAxis_matrix_inv_entry_01]
    | rw [oneAxis_matrix_inv_entry_10]
    | rw [oneAxis_matrix_inv_entry_11]
  all_goals try simp
  all_goals exact unitCharacter_mul_negative p hp

theorem oneAxis_conjugate_E :
    GL2Adjoint.conjugate (oneAxisMatrixUnit p hp) (torusBasisESl2 p hp) =
      torusCharacter O 1 unitWeight • torusBasisESl2 p hp := by
  apply Subtype.ext
  change
    (oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
        torusBasisE p hp *
        (((oneAxisMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) =
      torusCharacter O 1 unitWeight • torusBasisE p hp
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisE]
  all_goals first
    | rw [oneAxis_matrix_inv_entry_00]
    | rw [oneAxis_matrix_inv_entry_01]
    | rw [oneAxis_matrix_inv_entry_10]
    | rw [oneAxis_matrix_inv_entry_11]
  all_goals simp

theorem oneAxis_conjugate_F :
    GL2Adjoint.conjugate (oneAxisMatrixUnit p hp) (torusBasisFSl2 p hp) =
      torusCharacter O 1 (-unitWeight) • torusBasisFSl2 p hp := by
  apply Subtype.ext
  change
    (oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
        torusBasisF p hp *
        (((oneAxisMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) =
      torusCharacter O 1 (-unitWeight) • torusBasisF p hp
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisF]
  all_goals first
    | rw [oneAxis_matrix_inv_entry_00]
    | rw [oneAxis_matrix_inv_entry_01]

theorem oneAxis_representation_entry (i j : Fin 3) :
    GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) i j =
      if i = j then
        if i = 0 then 1
        else if i = 1 then torusCharacter O 1 unitWeight
        else torusCharacter O 1 (-unitWeight)
      else 0 := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  fin_cases j
  · change (GL2Adjoint.sl2CoordLinearEquiv TC)
      (GL2Adjoint.conjugate (oneAxisMatrixUnit p hp)
        ((GL2Adjoint.sl2CoordLinearEquiv TC).symm
          (Pi.single (0 : Fin 3) 1))) i = _
    rw [torus_symm_single_zero, oneAxis_conjugate_H]
    fin_cases i <;>
      simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisHSl2, torusBasisH]
  · change (GL2Adjoint.sl2CoordLinearEquiv TC)
      (GL2Adjoint.conjugate (oneAxisMatrixUnit p hp)
        ((GL2Adjoint.sl2CoordLinearEquiv TC).symm
          (Pi.single (1 : Fin 3) 1))) i = _
    rw [torus_symm_single_one, oneAxis_conjugate_E]
    fin_cases i <;>
      simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisESl2, torusBasisE]
  · change (GL2Adjoint.sl2CoordLinearEquiv TC)
      (GL2Adjoint.conjugate (oneAxisMatrixUnit p hp)
        ((GL2Adjoint.sl2CoordLinearEquiv TC).symm
          (Pi.single (2 : Fin 3) 1))) i = _
    rw [torus_symm_single_two, oneAxis_conjugate_F]
    fin_cases i <;>
      simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisFSl2, torusBasisF]

theorem oneAxis_representation_11 :
    GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) 1 1 =
      torusCharacter O 1 unitWeight := by
  rw [GL2Adjoint.representation_apply_eq_coord,
    torus_symm_single_one p hp]
  change (GL2Adjoint.conjugate (oneAxisMatrixUnit p hp)
      (torusBasisESl2 p hp)).1 0 1 = torusCharacter O 1 unitWeight
  change
    (((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
      torusBasisE p hp *
      (((oneAxisMatrixUnit p hp)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC)) 0 1) = torusCharacter O 1 unitWeight
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisE]
  rw [oneAxis_matrix_inv_entry_11]
  simp

theorem oneAxis_representation_22 :
    GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) 2 2 =
      torusCharacter O 1 (-unitWeight) := by
  rw [GL2Adjoint.representation_apply_eq_coord,
    torus_symm_single_two p hp]
  change (GL2Adjoint.conjugate (oneAxisMatrixUnit p hp)
      (torusBasisFSl2 p hp)).1 1 0 = torusCharacter O 1 (-unitWeight)
  change
    (((oneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC) *
      torusBasisF p hp *
      (((oneAxisMatrixUnit p hp)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC)) 1 0) = torusCharacter O 1 (-unitWeight)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisF]
  rw [oneAxis_matrix_inv_entry_00]

theorem map_universalAdjoint_oneAxis :
    Matrix.GeneralLinearGroup.map
        (oneAxisAlgHom p hp).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) := by
  calc
    Matrix.GeneralLinearGroup.map
        (oneAxisAlgHom p hp).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation TC
        (Matrix.GeneralLinearGroup.map
          (oneAxisAlgHom p hp).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_oneAxis]

theorem torusEmb_mk_entry_11 :
    torusEmb p hp
        ((GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 1 1)) =
      torusCharacter O 1 unitWeight := by
  change oneAxisDiagonal p hp
      (adjointBialgHom O
        (GeneralLinearCoordinate.entry (Fin 3) O 1 1)) = _
  rw [show adjointBialgHom O
      (GeneralLinearCoordinate.entry (Fin 3) O 1 1) =
        universalAdjointMatrix O 1 1 from coordinatePullback_entry O 1 1]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC => M 1 1)
    (map_universalAdjoint_oneAxis p hp)
  change oneAxisAlgHom p hp (universalAdjointMatrix O 1 1) =
    GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) 1 1 at h
  change oneAxisAlgHom p hp (universalAdjointMatrix O 1 1) =
    torusCharacter O 1 unitWeight
  rw [h]
  exact oneAxis_representation_11 p hp

theorem torusEmb_mk_entry_22 :
    torusEmb p hp
        ((GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 2 2)) =
      torusCharacter O 1 (-unitWeight) := by
  change oneAxisDiagonal p hp
      (adjointBialgHom O
        (GeneralLinearCoordinate.entry (Fin 3) O 2 2)) = _
  rw [show adjointBialgHom O
      (GeneralLinearCoordinate.entry (Fin 3) O 2 2) =
        universalAdjointMatrix O 2 2 from coordinatePullback_entry O 2 2]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC => M 2 2)
    (map_universalAdjoint_oneAxis p hp)
  change oneAxisAlgHom p hp (universalAdjointMatrix O 2 2) =
    GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) 2 2 at h
  change oneAxisAlgHom p hp (universalAdjointMatrix O 2 2) =
    torusCharacter O 1 (-unitWeight)
  rw [h]
  exact oneAxis_representation_22 p hp

theorem torusCharacter_mem_range (n : ℤ) :
    ∃ x : (GL2AdjointIntegralModel.integralPGL2 p hp).Coord,
      torusEmb p hp x = torusCharacter O 1 (fun _ => n) := by
  cases n with
  | ofNat n =>
      let x := (GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 1 1)
      refine ⟨x ^ n, ?_⟩
      calc
        torusEmb p hp (x ^ n) = torusCharacter O 1 (n • unitWeight) := by
          rw [map_pow, torusEmb_mk_entry_11,
            GL2SplitReductive.torusCharacter_pow]
        _ = torusCharacter O 1 (fun _ => (Int.ofNat n)) := by
          apply congrArg (torusCharacter O 1)
          funext i
          fin_cases i
          simp [unitWeight]
  | negSucc n =>
      let x := (GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 2 2)
      refine ⟨x ^ (n + 1), ?_⟩
      calc
        torusEmb p hp (x ^ (n + 1)) =
            torusCharacter O 1 ((n + 1) • (-unitWeight)) := by
          rw [map_pow, torusEmb_mk_entry_22,
            GL2SplitReductive.torusCharacter_pow]
        _ = torusCharacter O 1 (fun _ => Int.negSucc n) := by
          apply congrArg (torusCharacter O 1)
          funext i
          fin_cases i
          simp [unitWeight]
          omega

noncomputable def torusLaurent :
    (GL2AdjointIntegralModel.integralPGL2 p hp).Coord →ₐc[O]
      LaurentPolynomial O :=
  (splitTorusOneEquiv O).toBialgHom.comp (torusEmb p hp)

theorem splitTorusOneEquiv_character (n : ℤ) :
    splitTorusOneEquiv O (torusCharacter O 1 (fun _ => n)) =
      LaurentPolynomial.T n := by
  change splitTorusOneEquiv O
      ((LaurentPolynomial.T n : LaurentPolynomial O) ⊗ₜ[O] (1 : O)) =
    LaurentPolynomial.T n
  simpa using! splitTorusOneEquiv_tmul O
    (LaurentPolynomial.T n : LaurentPolynomial O) (1 : O)

theorem torusLaurent_T_mem_range (n : ℤ) :
    ∃ x : (GL2AdjointIntegralModel.integralPGL2 p hp).Coord,
      torusLaurent p hp x = LaurentPolynomial.T n := by
  obtain ⟨x, hx⟩ := torusCharacter_mem_range p hp n
  refine ⟨x, ?_⟩
  change splitTorusOneEquiv O (torusEmb p hp x) = LaurentPolynomial.T n
  rw [hx, splitTorusOneEquiv_character]

theorem torusLaurent_surjective :
    Function.Surjective (torusLaurent p hp) := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | C_mul_T n a =>
      obtain ⟨x, hx⟩ := torusLaurent_T_mem_range p hp n
      refine ⟨algebraMap O
        (GL2AdjointIntegralModel.integralPGL2 p hp).Coord a * x, ?_⟩
      have halg : torusLaurent p hp
          (algebraMap O
            (GL2AdjointIntegralModel.integralPGL2 p hp).Coord a) =
          algebraMap O (LaurentPolynomial O) a := by
        let F : (GL2AdjointIntegralModel.integralPGL2 p hp).Coord →ₐ[O]
            LaurentPolynomial O :=
          AlgHomClass.toAlgHom (torusLaurent p hp)
        exact F.commutes a
      rw [map_mul, halg, hx]
      rfl

theorem torusEmb_surjective :
    Function.Surjective (torusEmb p hp) := by
  intro z
  obtain ⟨x, hx⟩ := torusLaurent_surjective p hp
    (splitTorusOneEquiv O z)
  refine ⟨x, ?_⟩
  apply (splitTorusOneEquiv O).injective
  exact hx

theorem firstAxis_character (alpha : Fin 2 → ℤ) :
    firstAxis p hp (torusCharacter O 2 alpha) =
      torusCharacter O 1 (fun _ => alpha 0) := by
  change (splitTorusOneEquiv O).symm
      (splitTorusFirstProj O 1
        ((LaurentPolynomial.T (alpha 0) : LaurentPolynomial O) ⊗ₜ[O]
          ((LaurentPolynomial.T (alpha 1) : LaurentPolynomial O) ⊗ₜ[O]
            (1 : O)))) =
    (LaurentPolynomial.T (alpha 0) : LaurentPolynomial O) ⊗ₜ[O] (1 : O)
  rw [splitTorusFirstProj_tmul]
  simp
  exact splitTorusOneEquiv_symm_T p hp (alpha 0)

theorem firstAxis_neg_firstCharacter :
    firstAxis p hp
        (torusCharacter O 2 (-GL2SplitReductive.firstWeight)) =
      torusCharacter O 1 (-unitWeight) := by
  rw [firstAxis_character]
  apply congrArg (torusCharacter O 1)
  funext i
  fin_cases i
  simp [GL2SplitReductive.firstWeight, unitWeight]

theorem firstAxis_neg_secondCharacter :
    firstAxis p hp
        (torusCharacter O 2 (-GL2SplitReductive.secondWeight)) = 1 := by
  rw [firstAxis_character]
  change torusCharacter O 1 (fun _ => 0) = 1
  change (LaurentPolynomial.T 0 : LaurentPolynomial O) ⊗ₜ[O] (1 : O) = 1
  rw [LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]

/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
theorem firstAxis_antipodeMap_zero :
    firstAxis p hp ((TensorProduct.AlgebraTensorModule.map (HopfAlgebraStruct.antipode O)
      (TensorProduct.AlgebraTensorModule.map (HopfAlgebraStruct.antipode O) LinearMap.id))
        (0 : (splitTorus O 2).Coord)) = 0 := by
  rw [map_zero, map_zero]

@[simp]
theorem inverseOneAxisDiagonal_entry (i j : Fin 2) :
    AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp)
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      if i = j then
        if i = 0 then torusCharacter O 1 (-unitWeight) else 1
      else 0 := by
  change firstAxis p hp
    (GL2SplitReductive.diagonalTorus
      (HopfAlgebra.antipode O
        (GeneralLinearCoordinate.entry (Fin 2) O i j))) = _
  rw [GL2SplitReductive.diagonalTorus_antipode_apply,
    GL2SplitReductive.diagonalTorus_entry]
  split_ifs with hij hi
  · rw [GL2SplitReductive.torusCharacter_antipode]
    exact firstAxis_neg_firstCharacter p hp
  · rw [GL2SplitReductive.torusCharacter_antipode]
    exact firstAxis_neg_secondCharacter p hp
  · try simp
    all_goals first | exact firstAxis_antipodeMap_zero p hp | skip

theorem multiplyThreeMaps_entry_oneAxis
    (f : GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] TC)
    (g : GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] Polynomial O)
    (h : GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] TC)
    (i j : Fin 2) :
    AffineGroupHopf.multiplyThreeMaps
        (G := GeneralLinearCoordinate.affineGroup (Fin 2) O)
        (X := splitTorus O 1)
        (Y := AdditiveGroupCoordinate.affineGroup O)
        (Z := splitTorus O 1) f g h
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, f (GeneralLinearCoordinate.entry (Fin 2) O i a) ⊗ₜ[O]
        (∑ b, g (GeneralLinearCoordinate.entry (Fin 2) O a b) ⊗ₜ[O]
          h (GeneralLinearCoordinate.entry (Fin 2) O b j)) := by
  rw [AffineGroupHopf.multiplyThreeMaps,
    AffineGroupHopf.multiplyMaps_apply,
    GL2SplitReductive.gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro a _
  rw [AffineGroupHopf.multiplyMaps_apply,
    GL2SplitReductive.gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  rfl

theorem duplicateTorusFactor_tmul_oneAxis (s t : TC)
    (f : Polynomial O) :
    duplicateTorusFactor O 1 (s ⊗ₜ[O] (f ⊗ₜ[O] t)) =
      (s * t) ⊗ₜ[O] f := by
  simp [duplicateTorusFactor, Algebra.TensorProduct.tmul_mul_tmul]

theorem torusConjugationMap_entry_oneAxis
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup O) GL2)
    (i j : Fin 2) :
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp) u
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, ∑ b,
        (oneAxisDiagonal p hp
            (GeneralLinearCoordinate.entry (Fin 2) O i a) *
          AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp)
            (GeneralLinearCoordinate.entry (Fin 2) O b j)) ⊗ₜ[O]
          u (GeneralLinearCoordinate.entry (Fin 2) O a b) := by
  let E := GeneralLinearCoordinate.entry (Fin 2) O
  calc
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp) u (E i j) =
        duplicateTorusFactor O 1
          (AffineGroupHopf.multiplyThreeMaps
            (oneAxisDiagonal p hp).toSchemeHom u.toSchemeHom
            (AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp))
            (E i j)) := rfl
    _ = duplicateTorusFactor O 1
        (∑ a, oneAxisDiagonal p hp (E i a) ⊗ₜ[O]
          (∑ b, u (E a b) ⊗ₜ[O]
            AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp) (E b j))) :=
      congrArg (duplicateTorusFactor O 1)
        (multiplyThreeMaps_entry_oneAxis p hp
          (oneAxisDiagonal p hp).toSchemeHom u.toSchemeHom
          (AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp)) i j)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact duplicateTorusFactor_tmul_oneAxis p hp _ _ _

def upperWeightOne : Fin 1 → ℤ := unitWeight

def lowerWeightOne : Fin 1 → ℤ := -unitWeight

/-- Mathlib Dec 2026 helpers (clean instances for `exact`). -/
theorem aevalTC_one (y : TC ⊗[O] Polynomial O) : Polynomial.aeval y (1 : Polynomial O) = 1 :=
  map_one _

theorem aevalTC_zero (y : TC ⊗[O] Polynomial O) : Polynomial.aeval y (0 : Polynomial O) = 0 :=
  map_zero _

theorem upperRootWeightMap_entry_oneAxis (i j : Fin 2) :
    AffineGroupHopf.rootWeightMap upperWeightOne
        (GL2SplitReductive.upperRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      if i = j then 1
      else if i = 0 ∧ j = 1 then
        torusCharacter O 1 upperWeightOne ⊗ₜ[O] Polynomial.X
      else 0 := by
  change (Polynomial.aeval
    (torusCharacter O 1 upperWeightOne ⊗ₜ[O] Polynomial.X))
      (GL2SplitReductive.upperPullback
        (GeneralLinearCoordinate.entry (Fin 2) O i j)) = _
  rw [GL2SplitReductive.upperPullback_entry]
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact aevalTC_one p hp _ | exact aevalTC_zero p hp _ | exact map_one _ | exact map_zero _

theorem lowerRootWeightMap_entry_oneAxis (i j : Fin 2) :
    AffineGroupHopf.rootWeightMap lowerWeightOne
        (GL2SplitReductive.lowerRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      if i = j then 1
      else if i = 1 ∧ j = 0 then
        torusCharacter O 1 lowerWeightOne ⊗ₜ[O] Polynomial.X
      else 0 := by
  change (Polynomial.aeval
    (torusCharacter O 1 lowerWeightOne ⊗ₜ[O] Polynomial.X))
      (GL2SplitReductive.lowerPullback
        (GeneralLinearCoordinate.entry (Fin 2) O i j)) = _
  rw [GL2SplitReductive.lowerPullback_entry]
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact aevalTC_one p hp _ | exact aevalTC_zero p hp _ | exact map_one _ | exact map_zero _

theorem oneAxis_upperRoot_weight :
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp)
        (GL2SplitReductive.upperRoot (R := O)) =
      AffineGroupHopf.rootWeightMap upperWeightOne
        (GL2SplitReductive.upperRoot (R := O)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp)
        (GL2SplitReductive.upperRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, ∑ b,
        (oneAxisDiagonal p hp
            (GeneralLinearCoordinate.entry (Fin 2) O i a) *
          AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp)
            (GeneralLinearCoordinate.entry (Fin 2) O b j)) ⊗ₜ[O]
          GL2SplitReductive.upperRoot
            (GeneralLinearCoordinate.entry (Fin 2) O a b) :=
      torusConjugationMap_entry_oneAxis p hp
        (GL2SplitReductive.upperRoot (R := O)) i j
    _ = AffineGroupHopf.rootWeightMap upperWeightOne
        (GL2SplitReductive.upperRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_two]
      all_goals
        simp only [oneAxisDiagonal_entry, inverseOneAxisDiagonal_entry,
          GL2SplitReductive.upperRoot_entry]
      all_goals norm_num
      all_goals rw [upperRootWeightMap_entry_oneAxis]
      all_goals norm_num
      all_goals try simp only [upperWeightOne]
      all_goals try rw [unitCharacter_mul_negative p hp]
      all_goals exact
        (Algebra.TensorProduct.one_def
          (R := O) (A := TC) (B := Polynomial O)).symm

theorem oneAxis_lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp)
        (GL2SplitReductive.lowerRoot (R := O)) =
      AffineGroupHopf.rootWeightMap lowerWeightOne
        (GL2SplitReductive.lowerRoot (R := O)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp)
        (GL2SplitReductive.lowerRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, ∑ b,
        (oneAxisDiagonal p hp
            (GeneralLinearCoordinate.entry (Fin 2) O i a) *
          AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal p hp)
            (GeneralLinearCoordinate.entry (Fin 2) O b j)) ⊗ₜ[O]
          GL2SplitReductive.lowerRoot
            (GeneralLinearCoordinate.entry (Fin 2) O a b) :=
      torusConjugationMap_entry_oneAxis p hp
        (GL2SplitReductive.lowerRoot (R := O)) i j
    _ = AffineGroupHopf.rootWeightMap lowerWeightOne
        (GL2SplitReductive.lowerRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_two]
      all_goals
        simp only [oneAxisDiagonal_entry, inverseOneAxisDiagonal_entry,
          GL2SplitReductive.lowerRoot_entry]
      all_goals norm_num
      all_goals rw [lowerRootWeightMap_entry_oneAxis]
      all_goals norm_num
      all_goals try simp only [lowerWeightOne]
      all_goals try rw [unitCharacter_mul_negative p hp]
      all_goals exact
        (Algebra.TensorProduct.one_def
          (R := O) (A := TC) (B := Polynomial O)).symm

theorem upperRoot_weight :
    AffineGroupHopf.torusConjugationMap (torusEmb p hp)
        (upperRoot p hp) =
      AffineGroupHopf.rootWeightMap upperWeightOne (upperRoot p hp) := by
  calc
    AffineGroupHopf.torusConjugationMap (torusEmb p hp)
        (upperRoot p hp) =
      (AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp)
        (GL2SplitReductive.upperRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) :=
      AffineGroupHopf.torusConjugationMap_comp Q
        (oneAxisDiagonal p hp) (GL2SplitReductive.upperRoot (R := O))
    _ = (AffineGroupHopf.rootWeightMap upperWeightOne
        (GL2SplitReductive.upperRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) := by
      rw [oneAxis_upperRoot_weight]
    _ = AffineGroupHopf.rootWeightMap upperWeightOne (upperRoot p hp) :=
      (AffineGroupHopf.rootWeightMap_comp upperWeightOne Q
        (GL2SplitReductive.upperRoot (R := O))).symm

theorem lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap (torusEmb p hp)
        (lowerRoot p hp) =
      AffineGroupHopf.rootWeightMap lowerWeightOne (lowerRoot p hp) := by
  calc
    AffineGroupHopf.torusConjugationMap (torusEmb p hp)
        (lowerRoot p hp) =
      (AffineGroupHopf.torusConjugationMap (oneAxisDiagonal p hp)
        (GL2SplitReductive.lowerRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) :=
      AffineGroupHopf.torusConjugationMap_comp Q
        (oneAxisDiagonal p hp) (GL2SplitReductive.lowerRoot (R := O))
    _ = (AffineGroupHopf.rootWeightMap lowerWeightOne
        (GL2SplitReductive.lowerRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) := by
      rw [oneAxis_lowerRoot_weight]
    _ = AffineGroupHopf.rootWeightMap lowerWeightOne (lowerRoot p hp) :=
      (AffineGroupHopf.rootWeightMap_comp lowerWeightOne Q
        (GL2SplitReductive.lowerRoot (R := O))).symm

abbrev TorusTwoCoord := (splitTorus O 2).Coord

local notation "TC2" => TorusTwoCoord p hp

noncomputable def ratioCharacterUnit : TC2ˣ where
  val := torusCharacter O 2 GL2SplitReductive.upperWeight
  inv := torusCharacter O 2 GL2SplitReductive.lowerWeight
  val_inv := by
    change torusCharacter O 2 GL2SplitReductive.upperWeight *
      torusCharacter O 2 (-GL2SplitReductive.upperWeight) = 1
    exact GL2SplitReductive.torusCharacter_mul_neg
      (R := O) GL2SplitReductive.upperWeight
  inv_val := by
    change torusCharacter O 2 (-GL2SplitReductive.upperWeight) *
      torusCharacter O 2 GL2SplitReductive.upperWeight = 1
    exact GL2SplitReductive.torusCharacter_neg_mul
      (R := O) 2 GL2SplitReductive.upperWeight

noncomputable def ratioLaurentAlgHom : LaurentPolynomial O →ₐ[O] TC2 :=
  AddMonoidAlgebra.lift O TC2 ℤ
    ((Units.coeHom TC2).comp
      (zpowersHom TC2ˣ (ratioCharacterUnit p hp)))

/-- Mathlib Dec 2026 helper: `1 • x = x` on the rank-two torus coordinates. -/
theorem one_smul_TC2 (x : TC2) : (1 : O) • x = x := one_smul _ _

@[simp]
theorem ratioLaurentAlgHom_T_one :
    ratioLaurentAlgHom p hp (LaurentPolynomial.T 1) =
      torusCharacter O 2 GL2SplitReductive.upperWeight := by
  rw [LaurentPolynomial.T, ratioLaurentAlgHom,
    AddMonoidAlgebra.lift_single]
  simp [ratioCharacterUnit]
  all_goals first | exact one_smul_TC2 p hp _ | exact (one_smul_TC2 p hp _).trans ((congrArg Units.val (zpow_neg_one _)).trans rfl) | exact one_smul _ _ | skip

@[simp]
theorem ratioLaurentAlgHom_T_neg_one :
    ratioLaurentAlgHom p hp (LaurentPolynomial.T (-1)) =
      torusCharacter O 2 GL2SplitReductive.lowerWeight := by
  rw [LaurentPolynomial.T, ratioLaurentAlgHom,
    AddMonoidAlgebra.lift_single]
  simp [ratioCharacterUnit]
  all_goals first | exact one_smul_TC2 p hp _ | exact (one_smul_TC2 p hp _).trans ((congrArg Units.val (zpow_neg_one _)).trans rfl) | exact one_smul _ _ | skip

noncomputable def ratioAlgHom : TC →ₐ[O] TC2 :=
  (ratioLaurentAlgHom p hp).comp
    (splitTorusOneEquiv O).toAlgEquiv.toAlgHom

@[simp]
theorem ratioAlgHom_upperCharacter :
    ratioAlgHom p hp (torusCharacter O 1 upperWeightOne) =
      torusCharacter O 2 GL2SplitReductive.upperWeight := by
  change ratioLaurentAlgHom p hp
      (splitTorusOneEquiv O (torusCharacter O 1 upperWeightOne)) = _
  rw [show splitTorusOneEquiv O (torusCharacter O 1 upperWeightOne) =
      LaurentPolynomial.T 1 by
    simpa [upperWeightOne, unitWeight] using!
      (splitTorusOneEquiv_character p hp 1)]
  exact ratioLaurentAlgHom_T_one p hp

@[simp]
theorem ratioAlgHom_lowerCharacter :
    ratioAlgHom p hp (torusCharacter O 1 lowerWeightOne) =
      torusCharacter O 2 GL2SplitReductive.lowerWeight := by
  change ratioLaurentAlgHom p hp
      (splitTorusOneEquiv O (torusCharacter O 1 lowerWeightOne)) = _
  rw [show splitTorusOneEquiv O (torusCharacter O 1 lowerWeightOne) =
      LaurentPolynomial.T (-1) by
    simpa [lowerWeightOne, unitWeight] using!
      (splitTorusOneEquiv_character p hp (-1))]
  exact ratioLaurentAlgHom_T_neg_one p hp

noncomputable def secondCharacterUnit : TC2ˣ :=
  (GL2SplitReductive.torusCharacter_isUnit
    (R := O) 2 GL2SplitReductive.secondWeight).unit

@[simp]
theorem secondCharacterUnit_val :
    (secondCharacterUnit p hp : TC2) =
      torusCharacter O 2 GL2SplitReductive.secondWeight := by
  exact IsUnit.unit_spec
    (GL2SplitReductive.torusCharacter_isUnit
      (R := O) 2 GL2SplitReductive.secondWeight)

noncomputable def scalarSecondMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) TC2 :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (secondCharacterUnit p hp)

@[simp]
theorem scalarSecondMatrixUnit_entry (i j : Fin 2) :
    (scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) i j =
      if i = j then torusCharacter O 2 GL2SplitReductive.secondWeight else 0 := by
  change Matrix.diagonal
      (fun _ : Fin 2 => torusCharacter O 2 GL2SplitReductive.secondWeight) i j = _
  rw [Matrix.diagonal_apply]

noncomputable def ratioOneAxisMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) TC2 :=
  Matrix.GeneralLinearGroup.map (ratioAlgHom p hp).toRingHom
    (oneAxisMatrixUnit p hp)

@[simp]
theorem ratioOneAxisMatrixUnit_entry (i j : Fin 2) :
    (ratioOneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) i j =
      if i = j then
        if i = 0 then torusCharacter O 2 GL2SplitReductive.upperWeight else 1
      else 0 := by
  rw [ratioOneAxisMatrixUnit, Matrix.GeneralLinearGroup.map_apply,
    oneAxisMatrixUnit_entry]
  fin_cases i <;> fin_cases j
  · simpa [oneAxisMatrix, upperWeightOne] using!
      ratioAlgHom_upperCharacter p hp
  · simp [oneAxisMatrix]; first | exact map_zero (ratioAlgHom p hp) | exact map_one (ratioAlgHom p hp) | skip
  · simp [oneAxisMatrix]; first | exact map_zero (ratioAlgHom p hp) | exact map_one (ratioAlgHom p hp) | skip
  · simp [oneAxisMatrix]; first | exact map_zero (ratioAlgHom p hp) | exact map_one (ratioAlgHom p hp) | skip

theorem secondCharacter_mul_upperCharacter :
    torusCharacter O 2 GL2SplitReductive.secondWeight *
        torusCharacter O 2 GL2SplitReductive.upperWeight =
      torusCharacter O 2 GL2SplitReductive.firstWeight := by
  rw [GL2SplitReductive.torusCharacter_mul]
  congr
  funext i
  fin_cases i <;>
    simp [GL2SplitReductive.firstWeight, GL2SplitReductive.secondWeight,
      GL2SplitReductive.upperWeight]

/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
theorem zero_add_mul_one_TC2 (c : TC2) : 0 + c * 1 = c := by rw [zero_add, mul_one]

theorem scalarSecond_mul_ratioOneAxis :
    scalarSecondMatrixUnit p hp * ratioOneAxisMatrixUnit p hp =
      GL2SplitReductive.diagonalMatrixUnit (R := O) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change
    (((scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) *
      (ratioOneAxisMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2)) i j) = _
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [GL2SplitReductive.diagonalMatrixUnit,
    GL2SplitReductive.diagonalMatrix]
  all_goals first | exact add_zero (0 : TC2) | exact zero_add_mul_one_TC2 p hp _ | skip
  first
    | exact secondCharacter_mul_upperCharacter p hp
    | exact (add_zero _).trans (secondCharacter_mul_upperCharacter p hp)

theorem scalarSecond_conjugate (X : GL2Adjoint.sl2 TC2) :
    GL2Adjoint.conjugate (scalarSecondMatrixUnit p hp) X = X := by
  apply Subtype.ext
  have hcomm :
      (scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) * X.1 =
        X.1 * (scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) := by
    change Matrix.diagonal
        (fun _ : Fin 2 => torusCharacter O 2 GL2SplitReductive.secondWeight) * X.1 =
      X.1 * Matrix.diagonal
        (fun _ : Fin 2 => torusCharacter O 2 GL2SplitReductive.secondWeight)
    rw [← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal]
  change
    (scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) * X.1 *
        (((scalarSecondMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2) = X.1
  calc
    (scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) * X.1 *
        (((scalarSecondMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2) =
      X.1 * (scalarSecondMatrixUnit p hp : Matrix (Fin 2) (Fin 2) TC2) *
        (((scalarSecondMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2) :=
      congrArg
        (fun M : Matrix (Fin 2) (Fin 2) TC2 => M *
          (((scalarSecondMatrixUnit p hp)⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) TC2) :
              Matrix (Fin 2) (Fin 2) TC2)) hcomm
    _ = X.1 * ((scalarSecondMatrixUnit p hp :
          Matrix (Fin 2) (Fin 2) TC2) *
        (((scalarSecondMatrixUnit p hp)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2)) := Matrix.mul_assoc _ _ _
    _ = X.1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]
      simp

theorem scalarSecond_representation :
    GL2Adjoint.representation TC2 (scalarSecondMatrixUnit p hp) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [GL2Adjoint.representation_apply_eq_coord,
    scalarSecond_conjugate]
  rw [LinearEquiv.apply_symm_apply]
  classical
  by_cases h : i = j
  · subst j
    simp [Pi.single]
  · simp [Pi.single, h]

theorem diagonal_representation_eq_ratio :
    GL2Adjoint.representation TC2
        (GL2SplitReductive.diagonalMatrixUnit (R := O)) =
      Matrix.GeneralLinearGroup.map (ratioAlgHom p hp).toRingHom
        (GL2Adjoint.representation TC (oneAxisMatrixUnit p hp)) := by
  calc
    GL2Adjoint.representation TC2
        (GL2SplitReductive.diagonalMatrixUnit (R := O)) =
      GL2Adjoint.representation TC2
        (scalarSecondMatrixUnit p hp * ratioOneAxisMatrixUnit p hp) := by
          rw [scalarSecond_mul_ratioOneAxis]
    _ = GL2Adjoint.representation TC2 (scalarSecondMatrixUnit p hp) *
        GL2Adjoint.representation TC2 (ratioOneAxisMatrixUnit p hp) := map_mul _ _ _
    _ = GL2Adjoint.representation TC2 (ratioOneAxisMatrixUnit p hp) := by
      rw [scalarSecond_representation, one_mul]
    _ = Matrix.GeneralLinearGroup.map (ratioAlgHom p hp).toRingHom
        (GL2Adjoint.representation TC (oneAxisMatrixUnit p hp)) :=
      GL2Adjoint.representation_map _ _

theorem map_universalMatrix_diagonal :
    Matrix.GeneralLinearGroup.map
        (GL2SplitReductive.diagonalPullback (R := O)).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O) =
      GL2SplitReductive.diagonalMatrixUnit (R := O) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change GL2SplitReductive.diagonalPullback
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    GL2SplitReductive.diagonalMatrix (R := O) i j
  rw [GL2SplitReductive.diagonalPullback_entry]
  fin_cases i <;> fin_cases j <;>
    rfl

theorem map_universalAdjoint_diagonal :
    Matrix.GeneralLinearGroup.map
        (GL2SplitReductive.diagonalPullback (R := O)).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation TC2
        (GL2SplitReductive.diagonalMatrixUnit (R := O)) := by
  calc
    Matrix.GeneralLinearGroup.map
        (GL2SplitReductive.diagonalPullback (R := O)).toRingHom
        (universalAdjointMatrix O) =
      GL2Adjoint.representation TC2
        (Matrix.GeneralLinearGroup.map
          (GL2SplitReductive.diagonalPullback (R := O)).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_diagonal]

theorem adjoint_diagonal_ratio_entry (i j : Fin 3) :
    GL2SplitReductive.diagonalPullback
        (universalAdjointMatrix O i j) =
      ratioAlgHom p hp (oneAxisAlgHom p hp (universalAdjointMatrix O i j)) := by
  have hdiag := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC2 => M i j)
    (map_universalAdjoint_diagonal p hp)
  change GL2SplitReductive.diagonalPullback
      (universalAdjointMatrix O i j) =
    GL2Adjoint.representation TC2
      (GL2SplitReductive.diagonalMatrixUnit (R := O)) i j at hdiag
  have hratio := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC2 => M i j)
    (diagonal_representation_eq_ratio p hp)
  change GL2Adjoint.representation TC2
      (GL2SplitReductive.diagonalMatrixUnit (R := O)) i j =
    ratioAlgHom p hp
      (GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) i j) at hratio
  have hone := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC => M i j)
    (map_universalAdjoint_oneAxis p hp)
  change oneAxisAlgHom p hp (universalAdjointMatrix O i j) =
    GL2Adjoint.representation TC (oneAxisMatrixUnit p hp) i j at hone
  exact hdiag.trans (hratio.trans (congrArg (ratioAlgHom p hp) hone.symm))

theorem diagonal_comp_quotient_eq_ratio_comp_torus :
    (GL2SplitReductive.diagonalTorus (R := O)).toSchemeHom.comp
        (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) =
      (ratioAlgHom p hp).comp (torusEmb p hp).toSchemeHom := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ :=
    (GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom_surjective x
  have hcomp :
      ((GL2SplitReductive.diagonalTorus (R := O)).toSchemeHom.comp
        (Q : (PGL2).Coord →ₐ[O] (GL2).Coord)).comp
          (GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom =
      ((ratioAlgHom p hp).comp (torusEmb p hp).toSchemeHom).comp
          (GL2AdjointIntegralModel.integralAdjointKernel p hp).mkAlgHom := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    change GL2SplitReductive.diagonalPullback
        (adjointBialgHom O
          (GeneralLinearCoordinate.entry (Fin 3) O i j)) =
      ratioAlgHom p hp
        (oneAxisAlgHom p hp
          (adjointBialgHom O
            (GeneralLinearCoordinate.entry (Fin 3) O i j)))
    rw [show adjointBialgHom O
        (GeneralLinearCoordinate.entry (Fin 3) O i j) =
          universalAdjointMatrix O i j from coordinatePullback_entry O i j]
    exact adjoint_diagonal_ratio_entry p hp i j
  exact AlgHom.congr_fun hcomp a

theorem integralAdjointQuotient_injective :
    Function.Injective
      (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) := by
  exact Ideal.kerLiftAlg_injective
    (adjointBialgHom O :
      GeneralLinearCoordinate.Coordinate (Fin 3) O →ₐ[O]
        GeneralLinearCoordinate.Coordinate (Fin 2) O)

theorem generated_by_torus_and_roots
    (H : (PGL2).ClosedSubgroup)
    (hTorus : ∀ a ∈ H.ideal.toIdeal, torusEmb p hp a = 0)
    (hUpper : ∀ a ∈ H.ideal.toIdeal, upperRoot p hp a = 0)
    (hLower : ∀ a ∈ H.ideal.toIdeal, lowerRoot p hp a = 0) :
    H.ideal.toIdeal = ⊥ := by
  let HPull : (GL2).ClosedSubgroup :=
    ⟨HopfIdeal.map Q H.ideal⟩
  have hPullIdeal : HPull.ideal.toIdeal = ⊥ := by
    apply GL2SplitReductive.generated_by_diagonal_and_roots HPull
    · intro b hb
      let f : (GL2).Coord →ₐ[O] (T2).Coord :=
        (GL2SplitReductive.diagonalTorus (R := O)).toSchemeHom
      show f b = 0
      have hle : HPull.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change GL2SplitReductive.diagonalTorus (R := O) (Q x) = 0
        calc
          GL2SplitReductive.diagonalTorus (R := O) (Q x) =
              ratioAlgHom p hp (torusEmb p hp x) :=
            AlgHom.congr_fun
              (diagonal_comp_quotient_eq_ratio_comp_torus p hp) x
          _ = 0 := by rw [hTorus x hx, map_zero]
      exact RingHom.mem_ker.1 (hle hb)
    · intro b hb
      let f : (GL2).Coord →ₐ[O] Polynomial O :=
        (GL2SplitReductive.upperRoot (R := O)).toSchemeHom
      show f b = 0
      have hle : HPull.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change upperRoot p hp x = 0
        exact hUpper x hx
      exact RingHom.mem_ker.1 (hle hb)
    · intro b hb
      let f : (GL2).Coord →ₐ[O] Polynomial O :=
        (GL2SplitReductive.lowerRoot (R := O)).toSchemeHom
      show f b = 0
      have hle : HPull.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change lowerRoot p hp x = 0
        exact hLower x hx
      exact RingHom.mem_ker.1 (hle hb)
  apply bot_unique
  intro a ha
  have hmem : Q a ∈ HPull.ideal.toIdeal := Ideal.mem_map_of_mem _ ha
  rw [hPullIdeal] at hmem
  have hzero : Q a = 0 := by
    simpa only [Ideal.mem_bot] using! hmem
  exact (integralAdjointQuotient_injective p hp)
    (hzero.trans (map_zero Q).symm)

noncomputable def roots : Finset (Fin 1 → ℤ) :=
  {upperWeightOne, lowerWeightOne}

theorem mem_roots_iff (alpha : Fin 1 → ℤ) :
    alpha ∈ roots ↔ alpha = upperWeightOne ∨ alpha = lowerWeightOne := by
  simp [roots]

theorem upperWeightOne_ne_zero : upperWeightOne ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [upperWeightOne, unitWeight] at h0

theorem lowerWeightOne_ne_zero : lowerWeightOne ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [lowerWeightOne, unitWeight] at h0

theorem lowerWeightOne_ne_upperWeightOne :
    lowerWeightOne ≠ upperWeightOne := by
  intro h
  have h0 := congrFun h 0
  norm_num [lowerWeightOne, upperWeightOne, unitWeight] at h0

theorem roots_ne_zero (alpha : Fin 1 → ℤ) (halpha : alpha ∈ roots) :
    alpha ≠ 0 := by
  rcases (mem_roots_iff alpha).mp halpha with rfl | rfl
  · exact upperWeightOne_ne_zero
  · exact lowerWeightOne_ne_zero

theorem roots_neg (alpha : Fin 1 → ℤ) (halpha : alpha ∈ roots) :
    -alpha ∈ roots := by
  rw [mem_roots_iff] at halpha ⊢
  rcases halpha with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by simp [lowerWeightOne, upperWeightOne])

noncomputable def rootEmbedding
    (alpha : Fin 1 → ℤ) (_ : alpha ∈ roots) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup O) PGL2 :=
  if alpha = upperWeightOne then upperRoot p hp else lowerRoot p hp

theorem rootEmbedding_surjective
    (alpha : Fin 1 → ℤ) (halpha : alpha ∈ roots) :
    Function.Surjective (rootEmbedding p hp alpha halpha) := by
  by_cases h : alpha = upperWeightOne
  · simpa [rootEmbedding, h] using! upperRoot_surjective p hp
  · have halower : alpha = lowerWeightOne :=
      ((mem_roots_iff alpha).mp halpha).resolve_left h
    simpa [rootEmbedding, h, halower] using! lowerRoot_surjective p hp

theorem rootEmbedding_weight
    (alpha : Fin 1 → ℤ) (halpha : alpha ∈ roots) :
    AffineGroupHopf.torusConjugationMap (torusEmb p hp)
        (rootEmbedding p hp alpha halpha) =
      AffineGroupHopf.rootWeightMap alpha
        (rootEmbedding p hp alpha halpha) := by
  by_cases h : alpha = upperWeightOne
  · subst alpha
    simpa [rootEmbedding] using! upperRoot_weight p hp
  · have halower : alpha = lowerWeightOne :=
      ((mem_roots_iff alpha).mp halpha).resolve_left h
    subst alpha
    simpa [rootEmbedding, lowerWeightOne_ne_upperWeightOne] using!
      lowerRoot_weight p hp

noncomputable def splitReductiveDatum :
    AffineGroupHopf.SplitReductiveDatum PGL2 where
  flat := GL2AdjointIntegralModel.integralPGL2_flat p hp
  rank := 1
  torusEmb := torusEmb p hp
  torusEmb_surjective := torusEmb_surjective p hp
  roots := roots
  roots_ne_zero := roots_ne_zero
  roots_neg := roots_neg
  rootEmb := rootEmbedding p hp
  rootEmb_surjective := rootEmbedding_surjective p hp
  root_weight := rootEmbedding_weight p hp
  generated := by
    intro H hTorus hRoots
    apply generated_by_torus_and_roots p hp H hTorus
    · intro a ha
      have h := hRoots upperWeightOne (by simp [roots]) a ha
      simpa [rootEmbedding] using! h
    · intro a ha
      have h := hRoots lowerWeightOne (by simp [roots]) a ha
      simpa [rootEmbedding, lowerWeightOne_ne_upperWeightOne] using! h

/-- The integral `PGL₂` is weakly (root-generation) reductive (`IsReductive`):
it carries a weighted root-generation datum.  This is not SGA 3 reductivity. -/
theorem isReductive : AffineGroupHopf.IsReductive PGL2 :=
  ⟨splitReductiveDatum p hp⟩

end StandardModularPGL2SplitReductive
end VasiuICM
