import RequestProject.Vasiu.GL2AdjointGroup
import RequestProject.Vasiu.GL2SplitReductive

/-!
# Split reductivity of the represented rational PGL₂

The scheme-theoretic adjoint image of `GL₂/ℚ` admits its explicit rank-one
split torus and the two opposite root subgroups.  Generation is proved by
pulling a closed subgroup back along the injective adjoint quotient coordinate
map and applying the constructed `GL₂` big-cell theorem.  The full diagonal
torus descends through the ratio character `(a, b) ↦ a / b`.
-/

namespace VasiuICM
namespace GL2AdjointSplitReductive

open scoped TensorProduct Matrix

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
local notation "O" => ℚ
local notation "GL2" => GeneralLinearCoordinate.affineGroup (Fin 2) O
local notation "PGL2" => GL2Adjoint.pgl2
local notation "Q" => GL2Adjoint.adjointQuotient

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
        (gl2UpperAlgHom).toRingHom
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
  Matrix.GeneralLinearGroup.mk'' (upperInverseMatrix) (by
    rw [Matrix.det_fin_two]
    simp [upperInverseMatrix])

theorem upper_mul_inverseUnit :
    GL2SplitReductive.upperUnipotentMatrixUnit (R := O) *
      upperInverseUnit = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2SplitReductive.upperUnipotentMatrixUnit,
      GL2SplitReductive.upperUnipotentMatrix, upperInverseUnit,
      upperInverseMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_inv_eq :
    (GL2SplitReductive.upperUnipotentMatrixUnit (R := O))⁻¹ =
      upperInverseUnit := by
  apply mul_left_cancel
    (a := GL2SplitReductive.upperUnipotentMatrixUnit (R := O))
  simpa using! (upper_mul_inverseUnit).symm

noncomputable def basisF : Matrix (Fin 2) (Fin 2) (Polynomial O) :=
  !![0, 0; 1, 0]

noncomputable def basisFSl2 : GL2Adjoint.sl2 (Polynomial O) :=
  ⟨basisF, by
    change Matrix.trace (basisF) = 0
    simp [basisF, Matrix.trace_fin_two]⟩

theorem symm_single_two :
    (GL2Adjoint.sl2CoordLinearEquiv (Polynomial O)).symm
        (Pi.single 2 1) = basisFSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, basisFSl2, basisF, Pi.single]

theorem upper_representation_02 :
    GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.upperUnipotentMatrixUnit (R := O)) 0 2 =
      Polynomial.X := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  rw [symm_single_two]
  change (GL2Adjoint.conjugate
      (GL2SplitReductive.upperUnipotentMatrixUnit (R := O))
      (basisFSl2)).1 0 0 = Polynomial.X
  change
    (((GL2SplitReductive.upperUnipotentMatrixUnit (R := O) :
        Matrix (Fin 2) (Fin 2) (Polynomial O)) *
      basisF *
      (((GL2SplitReductive.upperUnipotentMatrixUnit (R := O))⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) (Polynomial O)) :
          Matrix (Fin 2) (Fin 2) (Polynomial O))) 0 0) = Polynomial.X
  rw [upper_inv_eq]
  change
    ((GL2SplitReductive.upperUnipotentMatrix (R := O) * basisF *
      upperInverseMatrix) 0 0) = Polynomial.X
  simp [GL2SplitReductive.upperUnipotentMatrix, basisF, upperInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem map_universalAdjoint_upper :
    Matrix.GeneralLinearGroup.map
        (gl2UpperAlgHom).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.upperUnipotentMatrixUnit (R := O)) := by
  calc
    Matrix.GeneralLinearGroup.map
        (gl2UpperAlgHom).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation (Polynomial O)
        (Matrix.GeneralLinearGroup.map
          (gl2UpperAlgHom).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_upper]

theorem upperRoot_generator :
    upperRoot
        ((GL2Adjoint.adjointKernel).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 0 2)) =
      Polynomial.X := by
  change GL2SplitReductive.upperRoot (R := O)
      (GL2Adjoint.adjointBialgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 0 2)) = Polynomial.X
  rw [show GL2Adjoint.adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) O 0 2) =
        GL2Adjoint.universalAdjointMatrix 0 2 from GL2Adjoint.coordinatePullback_entry 0 2]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) (Polynomial O) => M 0 2)
    (map_universalAdjoint_upper)
  change gl2UpperAlgHom (GL2Adjoint.universalAdjointMatrix 0 2) =
    GL2Adjoint.representation (Polynomial O)
      GL2SplitReductive.upperUnipotentMatrixUnit 0 2 at h
  change gl2UpperAlgHom (GL2Adjoint.universalAdjointMatrix 0 2) =
    Polynomial.X
  rw [h]
  exact upper_representation_02

theorem map_universalMatrix_lower :
    Matrix.GeneralLinearGroup.map
        (gl2LowerAlgHom).toRingHom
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
  Matrix.GeneralLinearGroup.mk'' (lowerInverseMatrix) (by
    rw [Matrix.det_fin_two]
    simp [lowerInverseMatrix])

theorem lower_mul_inverseUnit :
    GL2SplitReductive.lowerUnipotentMatrixUnit (R := O) *
      lowerInverseUnit = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2SplitReductive.lowerUnipotentMatrixUnit,
      GL2SplitReductive.lowerUnipotentMatrix, lowerInverseUnit,
      lowerInverseMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem lower_inv_eq :
    (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))⁻¹ =
      lowerInverseUnit := by
  apply mul_left_cancel
    (a := GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))
  simpa using! (lower_mul_inverseUnit).symm

noncomputable def basisE : Matrix (Fin 2) (Fin 2) (Polynomial O) :=
  !![0, 1; 0, 0]

noncomputable def basisESl2 : GL2Adjoint.sl2 (Polynomial O) :=
  ⟨basisE, by
    change Matrix.trace (basisE) = 0
    simp [basisE, Matrix.trace_fin_two]⟩

theorem symm_single_one :
    (GL2Adjoint.sl2CoordLinearEquiv (Polynomial O)).symm
        (Pi.single 1 1) = basisESl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, basisESl2, basisE, Pi.single]

theorem lower_representation_01 :
    GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O)) 0 1 =
      -Polynomial.X := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  rw [symm_single_one]
  change (GL2Adjoint.conjugate
      (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))
      (basisESl2)).1 0 0 = -Polynomial.X
  change
    (((GL2SplitReductive.lowerUnipotentMatrixUnit (R := O) :
        Matrix (Fin 2) (Fin 2) (Polynomial O)) *
      basisE *
      (((GL2SplitReductive.lowerUnipotentMatrixUnit (R := O))⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) (Polynomial O)) :
          Matrix (Fin 2) (Fin 2) (Polynomial O))) 0 0) = -Polynomial.X
  rw [lower_inv_eq]
  change
    ((GL2SplitReductive.lowerUnipotentMatrix (R := O) * basisE *
      lowerInverseMatrix) 0 0) = -Polynomial.X
  simp [GL2SplitReductive.lowerUnipotentMatrix, basisE, lowerInverseMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem map_universalAdjoint_lower :
    Matrix.GeneralLinearGroup.map
        (gl2LowerAlgHom).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation (Polynomial O)
        (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O)) := by
  calc
    Matrix.GeneralLinearGroup.map
        (gl2LowerAlgHom).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation (Polynomial O)
        (Matrix.GeneralLinearGroup.map
          (gl2LowerAlgHom).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_lower]

theorem lowerRoot_mk_generator :
    lowerRoot
        ((GL2Adjoint.adjointKernel).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 0 1)) =
      -Polynomial.X := by
  change GL2SplitReductive.lowerRoot (R := O)
      (GL2Adjoint.adjointBialgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 0 1)) = -Polynomial.X
  rw [show GL2Adjoint.adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) O 0 1) =
        GL2Adjoint.universalAdjointMatrix 0 1 from GL2Adjoint.coordinatePullback_entry 0 1]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) (Polynomial O) => M 0 1)
    (map_universalAdjoint_lower)
  change gl2LowerAlgHom (GL2Adjoint.universalAdjointMatrix 0 1) =
    GL2Adjoint.representation (Polynomial O)
      (GL2SplitReductive.lowerUnipotentMatrixUnit (R := O)) 0 1 at h
  change gl2LowerAlgHom (GL2Adjoint.universalAdjointMatrix 0 1) =
    -Polynomial.X
  rw [h]
  exact lower_representation_01

theorem lowerRoot_generator :
    lowerRoot
        (-((GL2Adjoint.adjointKernel).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 0 1))) =
      Polynomial.X := by
  rw [map_neg, lowerRoot_mk_generator, neg_neg]

theorem upperRoot_surjective :
    Function.Surjective (upperRoot) := by
  intro f
  let x := (GL2Adjoint.adjointKernel).mkAlgHom
    (GeneralLinearCoordinate.entry (Fin 3) O 0 2)
  refine ⟨Polynomial.aeval x f, ?_⟩
  have hx : upperRoot x = Polynomial.X := by
    dsimp [x]
    exact upperRoot_generator
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom (upperRoot).toSchemeHom x) f
  change Polynomial.aeval (upperRoot x) f =
    upperRoot (Polynomial.aeval x f) at h
  rw [hx] at h
  exact h.symm.trans (Polynomial.aeval_X_left_apply f)

theorem lowerRoot_surjective :
    Function.Surjective (lowerRoot) := by
  intro f
  let x := -((GL2Adjoint.adjointKernel).mkAlgHom
    (GeneralLinearCoordinate.entry (Fin 3) O 0 1))
  refine ⟨Polynomial.aeval x f, ?_⟩
  have hx : lowerRoot x = Polynomial.X := by
    dsimp [x]
    exact lowerRoot_generator
  have h := AlgHom.congr_fun
    (Polynomial.aeval_algHom (lowerRoot).toSchemeHom x) f
  change Polynomial.aeval (lowerRoot x) f =
    lowerRoot (Polynomial.aeval x f) at h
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
    (firstAxis)

noncomputable def torusEmb : AffineGroupHopf.Hom T1 PGL2 :=
  AffineGroupHopf.Hom.comp Q (oneAxisDiagonal)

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
    firstAxis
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
  exact splitTorusOneEquiv_symm_T 1

theorem firstAxis_secondCharacter :
    firstAxis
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
    oneAxisDiagonal
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      if i = j then
        if i = 0 then torusCharacter O 1 unitWeight else 1
      else 0 := by
  change firstAxis
    (GL2SplitReductive.diagonalTorus
      (GeneralLinearCoordinate.entry (Fin 2) O i j)) = _
  rw [GL2SplitReductive.diagonalTorus_entry]
  split_ifs with hij hi
  · exact firstAxis_firstCharacter
  · exact firstAxis_secondCharacter
  · simp <;> first | exact map_zero _ | exact map_one _ | skip

abbrev TorusCoord := (splitTorus O 1).Coord

local notation "TC" => TorusCoord

noncomputable def oneAxisAlgHom :
    GeneralLinearCoordinate.Coordinate (Fin 2) O →ₐ[O] TC :=
  (oneAxisDiagonal).toSchemeHom

noncomputable def oneAxisMatrix : Matrix (Fin 2) (Fin 2) TC :=
  !![torusCharacter O 1 unitWeight, 0; 0, 1]

theorem oneAxisMatrix_det :
    Matrix.det (oneAxisMatrix) = torusCharacter O 1 unitWeight := by
  rw [Matrix.det_fin_two]
  change torusCharacter O 1 unitWeight * 1 - 0 * 0 =
    torusCharacter O 1 unitWeight
  ring

noncomputable def firstAxisAlgHom :
    (splitTorus O 2).Coord →ₐ[O] TC :=
  (firstAxis).toSchemeHom

noncomputable def oneAxisMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) TC :=
  Matrix.GeneralLinearGroup.map (firstAxisAlgHom).toRingHom
    (GL2SplitReductive.diagonalMatrixUnit (R := O))

@[simp]
theorem oneAxisMatrixUnit_entry (i j : Fin 2) :
    (oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) i j =
      oneAxisMatrix i j := by
  rw [oneAxisMatrixUnit, Matrix.GeneralLinearGroup.map_apply]
  change firstAxis (GL2SplitReductive.diagonalMatrix i j) =
    oneAxisMatrix i j
  fin_cases i <;> fin_cases j
  · exact firstAxis_firstCharacter
  · simp [GL2SplitReductive.diagonalMatrix, oneAxisMatrix] <;> first | exact map_zero _ | exact map_one _ | skip
  · simp [GL2SplitReductive.diagonalMatrix, oneAxisMatrix] <;> first | exact map_zero _ | exact map_one _ | skip
  · exact firstAxis_secondCharacter

theorem map_universalMatrix_oneAxis :
    Matrix.GeneralLinearGroup.map
        (oneAxisAlgHom).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O) =
      oneAxisMatrixUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply,
    oneAxisMatrixUnit_entry]
  change oneAxisDiagonal
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    oneAxisMatrix i j
  rw [oneAxisDiagonal_entry]
  fin_cases i <;> fin_cases j <;>
    rfl

noncomputable def oneAxisInverseMatrix : Matrix (Fin 2) (Fin 2) TC :=
  !![torusCharacter O 1 (-unitWeight), 0; 0, 1]

theorem oneAxis_inv_entry_11 :
    (((oneAxisMatrixUnit)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 1 1 = 1 := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 1 1)
    (mul_inv_cancel (oneAxisMatrixUnit))
  change
    (((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 1 1) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 1 1 at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h

theorem oneAxis_inv_entry_00 :
    (((oneAxisMatrixUnit)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 0 0 =
      torusCharacter O 1 (-unitWeight) := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 0 0)
    (mul_inv_cancel (oneAxisMatrixUnit))
  change
    (((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 0 0) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 0 0 at h
  have hmul : torusCharacter O 1 unitWeight *
      (((oneAxisMatrixUnit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC) 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h
  apply (GL2SplitReductive.torusCharacter_isUnit
    (R := O) 1 unitWeight).mul_left_cancel
  calc
    torusCharacter O 1 unitWeight *
        (((oneAxisMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) 0 0 = 1 := hmul
    _ = torusCharacter O 1 unitWeight *
        torusCharacter O 1 (-unitWeight) := by
      rw [mul_comm]
      exact (GL2SplitReductive.torusCharacter_neg_mul
        (R := O) 1 unitWeight).symm

theorem oneAxis_matrix_inv_entry_11 :
    ((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC)⁻¹) 1 1 = 1 := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_11)

theorem oneAxis_matrix_inv_entry_00 :
    ((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC)⁻¹) 0 0 =
      torusCharacter O 1 (-unitWeight) := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_00)

theorem oneAxis_inv_entry_01 :
    (((oneAxisMatrixUnit)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 0 1 = 0 := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 0 1)
    (mul_inv_cancel (oneAxisMatrixUnit))
  change
    (((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 0 1) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 0 1 at h
  have hmul : torusCharacter O 1 unitWeight *
      (((oneAxisMatrixUnit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC) 0 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h
  apply (GL2SplitReductive.torusCharacter_isUnit
    (R := O) 1 unitWeight).mul_left_cancel
  simpa using! hmul

theorem oneAxis_inv_entry_10 :
    (((oneAxisMatrixUnit)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC) 1 0 = 0 := by
  have h := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) TC =>
      (g : Matrix (Fin 2) (Fin 2) TC) 1 0)
    (mul_inv_cancel (oneAxisMatrixUnit))
  change
    (((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
      (((oneAxisMatrixUnit)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) TC) :
          Matrix (Fin 2) (Fin 2) TC)) 1 0) =
      (1 : Matrix (Fin 2) (Fin 2) TC) 1 0 at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, oneAxisMatrix] using! h

theorem oneAxis_matrix_inv_entry_01 :
    ((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC)⁻¹) 0 1 = 0 := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_01)

theorem oneAxis_matrix_inv_entry_10 :
    ((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC)⁻¹) 1 0 = 0 := by
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using!
    (oneAxis_inv_entry_10)

noncomputable def torusBasisE : Matrix (Fin 2) (Fin 2) TC :=
  !![0, 1; 0, 0]

noncomputable def torusBasisESl2 : GL2Adjoint.sl2 TC :=
  ⟨torusBasisE, by
    change Matrix.trace (torusBasisE) = 0
    simp [torusBasisE, Matrix.trace_fin_two]⟩

theorem torus_symm_single_one :
    (GL2Adjoint.sl2CoordLinearEquiv TC).symm
        (Pi.single 1 1) = torusBasisESl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisESl2,
      torusBasisE, Pi.single]

noncomputable def torusBasisF : Matrix (Fin 2) (Fin 2) TC :=
  !![0, 0; 1, 0]

noncomputable def torusBasisFSl2 : GL2Adjoint.sl2 TC :=
  ⟨torusBasisF, by
    change Matrix.trace (torusBasisF) = 0
    simp [torusBasisF, Matrix.trace_fin_two]⟩

theorem torus_symm_single_two :
    (GL2Adjoint.sl2CoordLinearEquiv TC).symm
        (Pi.single 2 1) = torusBasisFSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisFSl2,
      torusBasisF, Pi.single]

noncomputable def torusBasisH : Matrix (Fin 2) (Fin 2) TC :=
  !![1, 0; 0, -1]

noncomputable def torusBasisHSl2 : GL2Adjoint.sl2 TC :=
  ⟨torusBasisH, by
    change Matrix.trace (torusBasisH) = 0
    simp [torusBasisH, Matrix.trace_fin_two]⟩

theorem torus_symm_single_zero :
    (GL2Adjoint.sl2CoordLinearEquiv TC).symm
        (Pi.single 0 1) = torusBasisHSl2 := by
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
    GL2Adjoint.conjugate (oneAxisMatrixUnit) (torusBasisHSl2) =
      torusBasisHSl2 := by
  apply Subtype.ext
  change
    (oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
        torusBasisH *
        (((oneAxisMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) =
      torusBasisH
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
  all_goals exact unitCharacter_mul_negative

theorem oneAxis_conjugate_E :
    GL2Adjoint.conjugate (oneAxisMatrixUnit) (torusBasisESl2) =
      torusCharacter O 1 unitWeight • torusBasisESl2 := by
  apply Subtype.ext
  change
    (oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
        torusBasisE *
        (((oneAxisMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) =
      torusCharacter O 1 unitWeight • torusBasisE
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
    GL2Adjoint.conjugate (oneAxisMatrixUnit) (torusBasisFSl2) =
      torusCharacter O 1 (-unitWeight) • torusBasisFSl2 := by
  apply Subtype.ext
  change
    (oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
        torusBasisF *
        (((oneAxisMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC) :
            Matrix (Fin 2) (Fin 2) TC) =
      torusCharacter O 1 (-unitWeight) • torusBasisF
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisF]
  all_goals first
    | rw [oneAxis_matrix_inv_entry_00]
    | rw [oneAxis_matrix_inv_entry_01]

theorem oneAxis_representation_entry (i j : Fin 3) :
    GL2Adjoint.representation TC (oneAxisMatrixUnit) i j =
      if i = j then
        if i = 0 then 1
        else if i = 1 then torusCharacter O 1 unitWeight
        else torusCharacter O 1 (-unitWeight)
      else 0 := by
  rw [GL2Adjoint.representation_apply_eq_coord]
  fin_cases j
  · change (GL2Adjoint.sl2CoordLinearEquiv TC)
      (GL2Adjoint.conjugate (oneAxisMatrixUnit)
        ((GL2Adjoint.sl2CoordLinearEquiv TC).symm
          (Pi.single (0 : Fin 3) 1))) i = _
    rw [torus_symm_single_zero, oneAxis_conjugate_H]
    fin_cases i <;>
      simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisHSl2, torusBasisH]
  · change (GL2Adjoint.sl2CoordLinearEquiv TC)
      (GL2Adjoint.conjugate (oneAxisMatrixUnit)
        ((GL2Adjoint.sl2CoordLinearEquiv TC).symm
          (Pi.single (1 : Fin 3) 1))) i = _
    rw [torus_symm_single_one, oneAxis_conjugate_E]
    fin_cases i <;>
      simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisESl2, torusBasisE]
  · change (GL2Adjoint.sl2CoordLinearEquiv TC)
      (GL2Adjoint.conjugate (oneAxisMatrixUnit)
        ((GL2Adjoint.sl2CoordLinearEquiv TC).symm
          (Pi.single (2 : Fin 3) 1))) i = _
    rw [torus_symm_single_two, oneAxis_conjugate_F]
    fin_cases i <;>
      simp [GL2Adjoint.sl2CoordLinearEquiv, torusBasisFSl2, torusBasisF]

theorem oneAxis_representation_11 :
    GL2Adjoint.representation TC (oneAxisMatrixUnit) 1 1 =
      torusCharacter O 1 unitWeight := by
  rw [GL2Adjoint.representation_apply_eq_coord,
    torus_symm_single_one]
  change (GL2Adjoint.conjugate (oneAxisMatrixUnit)
      (torusBasisESl2)).1 0 1 = torusCharacter O 1 unitWeight
  change
    (((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
      torusBasisE *
      (((oneAxisMatrixUnit)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC)) 0 1) = torusCharacter O 1 unitWeight
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisE]
  rw [oneAxis_matrix_inv_entry_11]
  simp

theorem oneAxis_representation_22 :
    GL2Adjoint.representation TC (oneAxisMatrixUnit) 2 2 =
      torusCharacter O 1 (-unitWeight) := by
  rw [GL2Adjoint.representation_apply_eq_coord,
    torus_symm_single_two]
  change (GL2Adjoint.conjugate (oneAxisMatrixUnit)
      (torusBasisFSl2)).1 1 0 = torusCharacter O 1 (-unitWeight)
  change
    (((oneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC) *
      torusBasisF *
      (((oneAxisMatrixUnit)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) TC) :
        Matrix (Fin 2) (Fin 2) TC)) 1 0) = torusCharacter O 1 (-unitWeight)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [oneAxisMatrixUnit_entry, oneAxisMatrix, torusBasisF]
  rw [oneAxis_matrix_inv_entry_00]

theorem map_universalAdjoint_oneAxis :
    Matrix.GeneralLinearGroup.map
        (oneAxisAlgHom).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation TC (oneAxisMatrixUnit) := by
  calc
    Matrix.GeneralLinearGroup.map
        (oneAxisAlgHom).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation TC
        (Matrix.GeneralLinearGroup.map
          (oneAxisAlgHom).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_oneAxis]

theorem torusEmb_mk_entry_11 :
    torusEmb
        ((GL2Adjoint.adjointKernel).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 1 1)) =
      torusCharacter O 1 unitWeight := by
  change oneAxisDiagonal
      (GL2Adjoint.adjointBialgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 1 1)) = _
  rw [show GL2Adjoint.adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) O 1 1) =
        GL2Adjoint.universalAdjointMatrix 1 1 from GL2Adjoint.coordinatePullback_entry 1 1]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC => M 1 1)
    (map_universalAdjoint_oneAxis)
  change oneAxisAlgHom (GL2Adjoint.universalAdjointMatrix 1 1) =
    GL2Adjoint.representation TC (oneAxisMatrixUnit) 1 1 at h
  change oneAxisAlgHom (GL2Adjoint.universalAdjointMatrix 1 1) =
    torusCharacter O 1 unitWeight
  rw [h]
  exact oneAxis_representation_11

theorem torusEmb_mk_entry_22 :
    torusEmb
        ((GL2Adjoint.adjointKernel).mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 3) O 2 2)) =
      torusCharacter O 1 (-unitWeight) := by
  change oneAxisDiagonal
      (GL2Adjoint.adjointBialgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 2 2)) = _
  rw [show GL2Adjoint.adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) O 2 2) =
        GL2Adjoint.universalAdjointMatrix 2 2 from GL2Adjoint.coordinatePullback_entry 2 2]
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC => M 2 2)
    (map_universalAdjoint_oneAxis)
  change oneAxisAlgHom (GL2Adjoint.universalAdjointMatrix 2 2) =
    GL2Adjoint.representation TC (oneAxisMatrixUnit) 2 2 at h
  change oneAxisAlgHom (GL2Adjoint.universalAdjointMatrix 2 2) =
    torusCharacter O 1 (-unitWeight)
  rw [h]
  exact oneAxis_representation_22

theorem torusCharacter_mem_range (n : ℤ) :
    ∃ x : (GL2Adjoint.pgl2).Coord,
      torusEmb x = torusCharacter O 1 (fun _ => n) := by
  cases n with
  | ofNat n =>
      let x := (GL2Adjoint.adjointKernel).mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 1 1)
      refine ⟨x ^ n, ?_⟩
      calc
        torusEmb (x ^ n) = torusCharacter O 1 (n • unitWeight) := by
          rw [map_pow, torusEmb_mk_entry_11,
            GL2SplitReductive.torusCharacter_pow]
        _ = torusCharacter O 1 (fun _ => (Int.ofNat n)) := by
          apply congrArg (torusCharacter O 1)
          funext i
          fin_cases i
          simp [unitWeight]
  | negSucc n =>
      let x := (GL2Adjoint.adjointKernel).mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 3) O 2 2)
      refine ⟨x ^ (n + 1), ?_⟩
      calc
        torusEmb (x ^ (n + 1)) =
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
    (GL2Adjoint.pgl2).Coord →ₐc[O]
      LaurentPolynomial O :=
  (splitTorusOneEquiv O).toBialgHom.comp (torusEmb)

theorem splitTorusOneEquiv_character (n : ℤ) :
    splitTorusOneEquiv O (torusCharacter O 1 (fun _ => n)) =
      LaurentPolynomial.T n := by
  change splitTorusOneEquiv O
      ((LaurentPolynomial.T n : LaurentPolynomial O) ⊗ₜ[O] (1 : O)) =
    LaurentPolynomial.T n
  simpa using! splitTorusOneEquiv_tmul O
    (LaurentPolynomial.T n : LaurentPolynomial O) (1 : O)

theorem torusLaurent_T_mem_range (n : ℤ) :
    ∃ x : (GL2Adjoint.pgl2).Coord,
      torusLaurent x = LaurentPolynomial.T n := by
  obtain ⟨x, hx⟩ := torusCharacter_mem_range n
  refine ⟨x, ?_⟩
  change splitTorusOneEquiv O (torusEmb x) = LaurentPolynomial.T n
  rw [hx, splitTorusOneEquiv_character]

theorem torusLaurent_surjective :
    Function.Surjective (torusLaurent) := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | C_mul_T n a =>
      obtain ⟨x, hx⟩ := torusLaurent_T_mem_range n
      refine ⟨algebraMap O
        (GL2Adjoint.pgl2).Coord a * x, ?_⟩
      have halg : torusLaurent
          (algebraMap O
            (GL2Adjoint.pgl2).Coord a) =
          algebraMap O (LaurentPolynomial O) a := by
        let F : (GL2Adjoint.pgl2).Coord →ₐ[O]
            LaurentPolynomial O :=
          AlgHomClass.toAlgHom (torusLaurent)
        exact F.commutes a
      rw [map_mul, halg, hx]
      rfl

theorem torusEmb_surjective :
    Function.Surjective (torusEmb) := by
  intro z
  obtain ⟨x, hx⟩ := torusLaurent_surjective
    (splitTorusOneEquiv O z)
  refine ⟨x, ?_⟩
  apply (splitTorusOneEquiv O).injective
  exact hx

theorem firstAxis_character (alpha : Fin 2 → ℤ) :
    firstAxis (torusCharacter O 2 alpha) =
      torusCharacter O 1 (fun _ => alpha 0) := by
  change (splitTorusOneEquiv O).symm
      (splitTorusFirstProj O 1
        ((LaurentPolynomial.T (alpha 0) : LaurentPolynomial O) ⊗ₜ[O]
          ((LaurentPolynomial.T (alpha 1) : LaurentPolynomial O) ⊗ₜ[O]
            (1 : O)))) =
    (LaurentPolynomial.T (alpha 0) : LaurentPolynomial O) ⊗ₜ[O] (1 : O)
  rw [splitTorusFirstProj_tmul]
  simp
  exact splitTorusOneEquiv_symm_T (alpha 0)

theorem firstAxis_neg_firstCharacter :
    firstAxis
        (torusCharacter O 2 (-GL2SplitReductive.firstWeight)) =
      torusCharacter O 1 (-unitWeight) := by
  rw [firstAxis_character]
  apply congrArg (torusCharacter O 1)
  funext i
  fin_cases i
  simp [GL2SplitReductive.firstWeight, unitWeight]

theorem firstAxis_neg_secondCharacter :
    firstAxis
        (torusCharacter O 2 (-GL2SplitReductive.secondWeight)) = 1 := by
  rw [firstAxis_character]
  change torusCharacter O 1 (fun _ => 0) = 1
  change (LaurentPolynomial.T 0 : LaurentPolynomial O) ⊗ₜ[O] (1 : O) = 1
  rw [LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]

/-- Mathlib Dec 2026 helper (clean instances for `exact`). -/
theorem firstAxis_antipodeMap_zero :
    firstAxis ((TensorProduct.AlgebraTensorModule.map (HopfAlgebraStruct.antipode O)
      (TensorProduct.AlgebraTensorModule.map (HopfAlgebraStruct.antipode O) LinearMap.id))
        (0 : (splitTorus O 2).Coord)) = 0 := by
  rw [map_zero, map_zero]

@[simp]
theorem inverseOneAxisDiagonal_entry (i j : Fin 2) :
    AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal)
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      if i = j then
        if i = 0 then torusCharacter O 1 (-unitWeight) else 1
      else 0 := by
  change firstAxis
    (GL2SplitReductive.diagonalTorus
      (HopfAlgebra.antipode O
        (GeneralLinearCoordinate.entry (Fin 2) O i j))) = _
  rw [GL2SplitReductive.diagonalTorus_antipode_apply,
    GL2SplitReductive.diagonalTorus_entry]
  split_ifs with hij hi
  · rw [GL2SplitReductive.torusCharacter_antipode]
    exact firstAxis_neg_firstCharacter
  · rw [GL2SplitReductive.torusCharacter_antipode]
    exact firstAxis_neg_secondCharacter
  · simp <;> first | exact map_zero _ | exact map_one _ | exact firstAxis_antipodeMap_zero | skip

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
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal) u
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, ∑ b,
        (oneAxisDiagonal
            (GeneralLinearCoordinate.entry (Fin 2) O i a) *
          AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal)
            (GeneralLinearCoordinate.entry (Fin 2) O b j)) ⊗ₜ[O]
          u (GeneralLinearCoordinate.entry (Fin 2) O a b) := by
  let E := GeneralLinearCoordinate.entry (Fin 2) O
  calc
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal) u (E i j) =
        duplicateTorusFactor O 1
          (AffineGroupHopf.multiplyThreeMaps
            (oneAxisDiagonal).toSchemeHom u.toSchemeHom
            (AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal))
            (E i j)) := rfl
    _ = duplicateTorusFactor O 1
        (∑ a, oneAxisDiagonal (E i a) ⊗ₜ[O]
          (∑ b, u (E a b) ⊗ₜ[O]
            AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal) (E b j))) :=
      congrArg (duplicateTorusFactor O 1)
        (multiplyThreeMaps_entry_oneAxis
          (oneAxisDiagonal).toSchemeHom u.toSchemeHom
          (AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal)) i j)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact duplicateTorusFactor_tmul_oneAxis _ _ _

def upperWeightOne : Fin 1 → ℤ := unitWeight

def lowerWeightOne : Fin 1 → ℤ := -unitWeight

/-- Mathlib Dec 2026 helpers: evaluation keeps `0` and `1` (stated with clean instances, so
that `exact` can match goals produced with other instance paths). -/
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
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | exact aevalTC_one _ | exact aevalTC_zero _ | exact map_zero _ | exact map_one _ | skip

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
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | exact aevalTC_one _ | exact aevalTC_zero _ | exact map_zero _ | exact map_one _ | skip

theorem oneAxis_upperRoot_weight :
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal)
        (GL2SplitReductive.upperRoot (R := O)) =
      AffineGroupHopf.rootWeightMap upperWeightOne
        (GL2SplitReductive.upperRoot (R := O)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal)
        (GL2SplitReductive.upperRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, ∑ b,
        (oneAxisDiagonal
            (GeneralLinearCoordinate.entry (Fin 2) O i a) *
          AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal)
            (GeneralLinearCoordinate.entry (Fin 2) O b j)) ⊗ₜ[O]
          GL2SplitReductive.upperRoot
            (GeneralLinearCoordinate.entry (Fin 2) O a b) :=
      torusConjugationMap_entry_oneAxis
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
      all_goals try rw [unitCharacter_mul_negative]
      all_goals exact
        (Algebra.TensorProduct.one_def
          (R := O) (A := TC) (B := Polynomial O)).symm

theorem oneAxis_lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal)
        (GL2SplitReductive.lowerRoot (R := O)) =
      AffineGroupHopf.rootWeightMap lowerWeightOne
        (GL2SplitReductive.lowerRoot (R := O)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap (oneAxisDiagonal)
        (GL2SplitReductive.lowerRoot (R := O))
        (GeneralLinearCoordinate.entry (Fin 2) O i j) =
      ∑ a, ∑ b,
        (oneAxisDiagonal
            (GeneralLinearCoordinate.entry (Fin 2) O i a) *
          AffineGroupHopf.inverseSchemeHom (oneAxisDiagonal)
            (GeneralLinearCoordinate.entry (Fin 2) O b j)) ⊗ₜ[O]
          GL2SplitReductive.lowerRoot
            (GeneralLinearCoordinate.entry (Fin 2) O a b) :=
      torusConjugationMap_entry_oneAxis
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
      all_goals try rw [unitCharacter_mul_negative]
      all_goals exact
        (Algebra.TensorProduct.one_def
          (R := O) (A := TC) (B := Polynomial O)).symm

theorem upperRoot_weight :
    AffineGroupHopf.torusConjugationMap (torusEmb)
        (upperRoot) =
      AffineGroupHopf.rootWeightMap upperWeightOne (upperRoot) := by
  calc
    AffineGroupHopf.torusConjugationMap (torusEmb)
        (upperRoot) =
      (AffineGroupHopf.torusConjugationMap (oneAxisDiagonal)
        (GL2SplitReductive.upperRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) :=
      AffineGroupHopf.torusConjugationMap_comp Q
        (oneAxisDiagonal) (GL2SplitReductive.upperRoot (R := O))
    _ = (AffineGroupHopf.rootWeightMap upperWeightOne
        (GL2SplitReductive.upperRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) := by
      rw [oneAxis_upperRoot_weight]
    _ = AffineGroupHopf.rootWeightMap upperWeightOne (upperRoot) :=
      (AffineGroupHopf.rootWeightMap_comp upperWeightOne Q
        (GL2SplitReductive.upperRoot (R := O))).symm

theorem lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap (torusEmb)
        (lowerRoot) =
      AffineGroupHopf.rootWeightMap lowerWeightOne (lowerRoot) := by
  calc
    AffineGroupHopf.torusConjugationMap (torusEmb)
        (lowerRoot) =
      (AffineGroupHopf.torusConjugationMap (oneAxisDiagonal)
        (GL2SplitReductive.lowerRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) :=
      AffineGroupHopf.torusConjugationMap_comp Q
        (oneAxisDiagonal) (GL2SplitReductive.lowerRoot (R := O))
    _ = (AffineGroupHopf.rootWeightMap lowerWeightOne
        (GL2SplitReductive.lowerRoot (R := O))).comp
          (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) := by
      rw [oneAxis_lowerRoot_weight]
    _ = AffineGroupHopf.rootWeightMap lowerWeightOne (lowerRoot) :=
      (AffineGroupHopf.rootWeightMap_comp lowerWeightOne Q
        (GL2SplitReductive.lowerRoot (R := O))).symm

abbrev TorusTwoCoord := (splitTorus O 2).Coord

local notation "TC2" => TorusTwoCoord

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
      (zpowersHom TC2ˣ (ratioCharacterUnit)))

/-- Mathlib Dec 2026 helper: `1 • x = x` on the rank-two torus coordinates. -/
theorem one_smul_TC2 (x : TC2) : (1 : O) • x = x := one_smul _ _

@[simp]
theorem ratioLaurentAlgHom_T_one :
    ratioLaurentAlgHom (LaurentPolynomial.T 1) =
      torusCharacter O 2 GL2SplitReductive.upperWeight := by
  rw [LaurentPolynomial.T, ratioLaurentAlgHom,
    AddMonoidAlgebra.lift_single]
  simp [ratioCharacterUnit]
  all_goals first | exact one_smul_TC2 _ | exact (one_smul_TC2 _).trans ((congrArg Units.val (zpow_neg_one _)).trans rfl) | exact one_smul _ _ | skip

@[simp]
theorem ratioLaurentAlgHom_T_neg_one :
    ratioLaurentAlgHom (LaurentPolynomial.T (-1)) =
      torusCharacter O 2 GL2SplitReductive.lowerWeight := by
  rw [LaurentPolynomial.T, ratioLaurentAlgHom,
    AddMonoidAlgebra.lift_single]
  simp [ratioCharacterUnit]
  all_goals first | exact one_smul_TC2 _ | exact (one_smul_TC2 _).trans ((congrArg Units.val (zpow_neg_one _)).trans rfl) | exact one_smul _ _ | skip

noncomputable def ratioAlgHom : TC →ₐ[O] TC2 :=
  (ratioLaurentAlgHom).comp
    (splitTorusOneEquiv O).toAlgEquiv.toAlgHom

@[simp]
theorem ratioAlgHom_upperCharacter :
    ratioAlgHom (torusCharacter O 1 upperWeightOne) =
      torusCharacter O 2 GL2SplitReductive.upperWeight := by
  change ratioLaurentAlgHom
      (splitTorusOneEquiv O (torusCharacter O 1 upperWeightOne)) = _
  rw [show splitTorusOneEquiv O (torusCharacter O 1 upperWeightOne) =
      LaurentPolynomial.T 1 by
    simpa [upperWeightOne, unitWeight] using!
      (splitTorusOneEquiv_character 1)]
  exact ratioLaurentAlgHom_T_one

@[simp]
theorem ratioAlgHom_lowerCharacter :
    ratioAlgHom (torusCharacter O 1 lowerWeightOne) =
      torusCharacter O 2 GL2SplitReductive.lowerWeight := by
  change ratioLaurentAlgHom
      (splitTorusOneEquiv O (torusCharacter O 1 lowerWeightOne)) = _
  rw [show splitTorusOneEquiv O (torusCharacter O 1 lowerWeightOne) =
      LaurentPolynomial.T (-1) by
    simpa [lowerWeightOne, unitWeight] using!
      (splitTorusOneEquiv_character (-1))]
  exact ratioLaurentAlgHom_T_neg_one

noncomputable def secondCharacterUnit : TC2ˣ :=
  (GL2SplitReductive.torusCharacter_isUnit
    (R := O) 2 GL2SplitReductive.secondWeight).unit

@[simp]
theorem secondCharacterUnit_val :
    (secondCharacterUnit : TC2) =
      torusCharacter O 2 GL2SplitReductive.secondWeight := by
  exact IsUnit.unit_spec
    (GL2SplitReductive.torusCharacter_isUnit
      (R := O) 2 GL2SplitReductive.secondWeight)

noncomputable def scalarSecondMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) TC2 :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (secondCharacterUnit)

@[simp]
theorem scalarSecondMatrixUnit_entry (i j : Fin 2) :
    (scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) i j =
      if i = j then torusCharacter O 2 GL2SplitReductive.secondWeight else 0 := by
  change Matrix.diagonal
      (fun _ : Fin 2 => torusCharacter O 2 GL2SplitReductive.secondWeight) i j = _
  rw [Matrix.diagonal_apply]

noncomputable def ratioOneAxisMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) TC2 :=
  Matrix.GeneralLinearGroup.map (ratioAlgHom).toRingHom
    (oneAxisMatrixUnit)

@[simp]
theorem ratioOneAxisMatrixUnit_entry (i j : Fin 2) :
    (ratioOneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) i j =
      if i = j then
        if i = 0 then torusCharacter O 2 GL2SplitReductive.upperWeight else 1
      else 0 := by
  rw [ratioOneAxisMatrixUnit, Matrix.GeneralLinearGroup.map_apply,
    oneAxisMatrixUnit_entry]
  fin_cases i <;> fin_cases j
  · simpa [oneAxisMatrix, upperWeightOne] using!
      ratioAlgHom_upperCharacter
  · simp [oneAxisMatrix]; first | exact map_zero ratioAlgHom | exact map_one ratioAlgHom | skip
  · simp [oneAxisMatrix]; first | exact map_zero ratioAlgHom | exact map_one ratioAlgHom | skip
  · simp [oneAxisMatrix]; first | exact map_zero ratioAlgHom | exact map_one ratioAlgHom | skip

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
    scalarSecondMatrixUnit * ratioOneAxisMatrixUnit =
      GL2SplitReductive.diagonalMatrixUnit (R := O) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change
    (((scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) *
      (ratioOneAxisMatrixUnit : Matrix (Fin 2) (Fin 2) TC2)) i j) = _
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [GL2SplitReductive.diagonalMatrixUnit,
    GL2SplitReductive.diagonalMatrix]
  all_goals first | exact add_zero (0 : TC2) | exact zero_add_mul_one_TC2 _ | skip
  first
    | exact secondCharacter_mul_upperCharacter
    | exact (add_zero _).trans secondCharacter_mul_upperCharacter
    | (erw [add_zero]; exact secondCharacter_mul_upperCharacter)

theorem scalarSecond_conjugate (X : GL2Adjoint.sl2 TC2) :
    GL2Adjoint.conjugate (scalarSecondMatrixUnit) X = X := by
  apply Subtype.ext
  have hcomm :
      (scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) * X.1 =
        X.1 * (scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) := by
    change Matrix.diagonal
        (fun _ : Fin 2 => torusCharacter O 2 GL2SplitReductive.secondWeight) * X.1 =
      X.1 * Matrix.diagonal
        (fun _ : Fin 2 => torusCharacter O 2 GL2SplitReductive.secondWeight)
    rw [← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal]
  change
    (scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) * X.1 *
        (((scalarSecondMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2) = X.1
  calc
    (scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) * X.1 *
        (((scalarSecondMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2) =
      X.1 * (scalarSecondMatrixUnit : Matrix (Fin 2) (Fin 2) TC2) *
        (((scalarSecondMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2) :=
      congrArg
        (fun M : Matrix (Fin 2) (Fin 2) TC2 => M *
          (((scalarSecondMatrixUnit)⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) TC2) :
              Matrix (Fin 2) (Fin 2) TC2)) hcomm
    _ = X.1 * ((scalarSecondMatrixUnit :
          Matrix (Fin 2) (Fin 2) TC2) *
        (((scalarSecondMatrixUnit)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) TC2) :
            Matrix (Fin 2) (Fin 2) TC2)) := Matrix.mul_assoc _ _ _
    _ = X.1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]
      simp

theorem scalarSecond_representation :
    GL2Adjoint.representation TC2 (scalarSecondMatrixUnit) = 1 := by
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
      Matrix.GeneralLinearGroup.map (ratioAlgHom).toRingHom
        (GL2Adjoint.representation TC (oneAxisMatrixUnit)) := by
  calc
    GL2Adjoint.representation TC2
        (GL2SplitReductive.diagonalMatrixUnit (R := O)) =
      GL2Adjoint.representation TC2
        (scalarSecondMatrixUnit * ratioOneAxisMatrixUnit) := by
          rw [scalarSecond_mul_ratioOneAxis]
    _ = GL2Adjoint.representation TC2 (scalarSecondMatrixUnit) *
        GL2Adjoint.representation TC2 (ratioOneAxisMatrixUnit) := map_mul _ _ _
    _ = GL2Adjoint.representation TC2 (ratioOneAxisMatrixUnit) := by
      rw [scalarSecond_representation, one_mul]
    _ = Matrix.GeneralLinearGroup.map (ratioAlgHom).toRingHom
        (GL2Adjoint.representation TC (oneAxisMatrixUnit)) :=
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
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation TC2
        (GL2SplitReductive.diagonalMatrixUnit (R := O)) := by
  calc
    Matrix.GeneralLinearGroup.map
        (GL2SplitReductive.diagonalPullback (R := O)).toRingHom
        (GL2Adjoint.universalAdjointMatrix) =
      GL2Adjoint.representation TC2
        (Matrix.GeneralLinearGroup.map
          (GL2SplitReductive.diagonalPullback (R := O)).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = _ := by rw [map_universalMatrix_diagonal]

theorem adjoint_diagonal_ratio_entry (i j : Fin 3) :
    GL2SplitReductive.diagonalPullback
        (GL2Adjoint.universalAdjointMatrix i j) =
      ratioAlgHom (oneAxisAlgHom (GL2Adjoint.universalAdjointMatrix i j)) := by
  have hdiag := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC2 => M i j)
    (map_universalAdjoint_diagonal)
  change GL2SplitReductive.diagonalPullback
      (GL2Adjoint.universalAdjointMatrix i j) =
    GL2Adjoint.representation TC2
      (GL2SplitReductive.diagonalMatrixUnit (R := O)) i j at hdiag
  have hratio := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC2 => M i j)
    (diagonal_representation_eq_ratio)
  change GL2Adjoint.representation TC2
      (GL2SplitReductive.diagonalMatrixUnit (R := O)) i j =
    ratioAlgHom
      (GL2Adjoint.representation TC (oneAxisMatrixUnit) i j) at hratio
  have hone := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) TC => M i j)
    (map_universalAdjoint_oneAxis)
  change oneAxisAlgHom (GL2Adjoint.universalAdjointMatrix i j) =
    GL2Adjoint.representation TC (oneAxisMatrixUnit) i j at hone
  exact hdiag.trans (hratio.trans (congrArg (ratioAlgHom) hone.symm))

theorem diagonal_comp_quotient_eq_ratio_comp_torus :
    (GL2SplitReductive.diagonalTorus (R := O)).toSchemeHom.comp
        (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) =
      (ratioAlgHom).comp (torusEmb).toSchemeHom := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ :=
    (GL2Adjoint.adjointKernel).mkAlgHom_surjective x
  have hcomp :
      ((GL2SplitReductive.diagonalTorus (R := O)).toSchemeHom.comp
        (Q : (PGL2).Coord →ₐ[O] (GL2).Coord)).comp
          (GL2Adjoint.adjointKernel).mkAlgHom =
      ((ratioAlgHom).comp (torusEmb).toSchemeHom).comp
          (GL2Adjoint.adjointKernel).mkAlgHom := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    change GL2SplitReductive.diagonalPullback
        (GL2Adjoint.adjointBialgHom
          (GeneralLinearCoordinate.entry (Fin 3) O i j)) =
      ratioAlgHom
        (oneAxisAlgHom
          (GL2Adjoint.adjointBialgHom
            (GeneralLinearCoordinate.entry (Fin 3) O i j)))
    rw [show GL2Adjoint.adjointBialgHom
        (GeneralLinearCoordinate.entry (Fin 3) O i j) =
          GL2Adjoint.universalAdjointMatrix i j from GL2Adjoint.coordinatePullback_entry i j]
    exact adjoint_diagonal_ratio_entry i j
  exact AlgHom.congr_fun hcomp a

theorem adjointQuotient_injective :
    Function.Injective
      (Q : (PGL2).Coord →ₐ[O] (GL2).Coord) := by
  exact Ideal.kerLiftAlg_injective
    (GL2Adjoint.adjointBialgHom :
      GeneralLinearCoordinate.Coordinate (Fin 3) O →ₐ[O]
        GeneralLinearCoordinate.Coordinate (Fin 2) O)

theorem generated_by_torus_and_roots
    (H : (PGL2).ClosedSubgroup)
    (hTorus : ∀ a ∈ H.ideal.toIdeal, torusEmb a = 0)
    (hUpper : ∀ a ∈ H.ideal.toIdeal, upperRoot a = 0)
    (hLower : ∀ a ∈ H.ideal.toIdeal, lowerRoot a = 0) :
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
              ratioAlgHom (torusEmb x) :=
            AlgHom.congr_fun
              (diagonal_comp_quotient_eq_ratio_comp_torus) x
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
        change upperRoot x = 0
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
        change lowerRoot x = 0
        exact hLower x hx
      exact RingHom.mem_ker.1 (hle hb)
  apply bot_unique
  intro a ha
  have hmem : Q a ∈ HPull.ideal.toIdeal := Ideal.mem_map_of_mem _ ha
  rw [hPullIdeal] at hmem
  have hzero : Q a = 0 := by
    simpa only [Ideal.mem_bot] using! hmem
  exact adjointQuotient_injective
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
  if alpha = upperWeightOne then upperRoot else lowerRoot

theorem rootEmbedding_surjective
    (alpha : Fin 1 → ℤ) (halpha : alpha ∈ roots) :
    Function.Surjective (rootEmbedding alpha halpha) := by
  by_cases h : alpha = upperWeightOne
  · simpa [rootEmbedding, h] using! upperRoot_surjective
  · have halower : alpha = lowerWeightOne :=
      ((mem_roots_iff alpha).mp halpha).resolve_left h
    simpa [rootEmbedding, h, halower] using! lowerRoot_surjective

theorem rootEmbedding_weight
    (alpha : Fin 1 → ℤ) (halpha : alpha ∈ roots) :
    AffineGroupHopf.torusConjugationMap (torusEmb)
        (rootEmbedding alpha halpha) =
      AffineGroupHopf.rootWeightMap alpha
        (rootEmbedding alpha halpha) := by
  by_cases h : alpha = upperWeightOne
  · subst alpha
    simpa [rootEmbedding] using! upperRoot_weight
  · have halower : alpha = lowerWeightOne :=
      ((mem_roots_iff alpha).mp halpha).resolve_left h
    subst alpha
    simpa [rootEmbedding, lowerWeightOne_ne_upperWeightOne] using!
      lowerRoot_weight

noncomputable def splitReductiveDatum :
    AffineGroupHopf.SplitReductiveDatum PGL2 where
  flat := by infer_instance
  rank := 1
  torusEmb := torusEmb
  torusEmb_surjective := torusEmb_surjective
  roots := roots
  roots_ne_zero := roots_ne_zero
  roots_neg := roots_neg
  rootEmb := rootEmbedding
  rootEmb_surjective := rootEmbedding_surjective
  root_weight := rootEmbedding_weight
  generated := by
    intro H hTorus hRoots
    apply generated_by_torus_and_roots H hTorus
    · intro a ha
      have h := hRoots upperWeightOne (by simp [roots]) a ha
      simpa [rootEmbedding] using! h
    · intro a ha
      have h := hRoots lowerWeightOne (by simp [roots]) a ha
      simpa [rootEmbedding, lowerWeightOne_ne_upperWeightOne] using! h

/-- `PGL₂` is weakly (root-generation) reductive (`IsReductive`): it carries a
weighted root-generation datum.  This is not SGA 3 reductivity. -/
theorem isReductive : AffineGroupHopf.IsReductive PGL2 :=
  ⟨splitReductiveDatum⟩

end GL2AdjointSplitReductive
end VasiuICM

#print axioms VasiuICM.GL2AdjointSplitReductive.torusEmb_surjective

#print axioms VasiuICM.GL2AdjointSplitReductive.generated_by_torus_and_roots

#print axioms VasiuICM.GL2AdjointSplitReductive.rootEmbedding_weight

#print axioms VasiuICM.GL2AdjointSplitReductive.splitReductiveDatum

#print axioms VasiuICM.GL2AdjointSplitReductive.isReductive
