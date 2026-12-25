import RequestProject.Vasiu.ModularCurveCMSpecialPair
import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Concrete.AffineGroupTransport
import RequestProject.Conditional.AE3QuotientBialgBaseChange

set_option backward.isDefEq.respectTransparency false

namespace VasiuICM.CMDirectTorusSplit

open scoped TensorProduct
open ComplexMultiplicationTorus GL2SplitReductive

noncomputable local instance : HopfAlgebra ℂ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℂ

abbrev A := (ComplexMultiplicationTorus.affineGroup ℂ).Coord
abbrev S := (splitTorus ℂ 2).Coord
abbrev L := LaurentPolynomial ℂ

noncomputable abbrev q : GeneralLinearCoordinate.Coordinate (Fin 2) ℂ →ₐ[ℂ] A :=
  (ComplexMultiplicationTorus.shapeHopfIdeal ℂ).mkAlgHom

noncomputable def U : S := torusCharacter ℂ 2 firstWeight
noncomputable def V : S := torusCharacter ℂ 2 secondWeight

noncomputable def splitMatrix : Matrix (Fin 2) (Fin 2) S :=
  !![(algebraMap ℂ S (1 / 2)) * (U + V),
      (algebraMap ℂ S (Complex.I / 2)) * (U - V);
     -(algebraMap ℂ S (Complex.I / 2)) * (U - V),
      (algebraMap ℂ S (1 / 2)) * (U + V)]

theorem splitMatrix_det : splitMatrix.det = U * V := by
  rw [Matrix.det_fin_two]
  simp only [splitMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  have hi : algebraMap ℂ S (Complex.I / 2) * algebraMap ℂ S (Complex.I / 2) =
      -(algebraMap ℂ S (1 / 4)) := by
    calc
      _ = algebraMap ℂ S ((Complex.I / 2) * (Complex.I / 2)) :=
        ((algebraMap ℂ S).map_mul _ _).symm
      _ = algebraMap ℂ S (-(1 / 4)) := by
        congr 1
        rw [div_mul_div_comm, Complex.I_mul_I]
        norm_num
      _ = _ := map_neg (algebraMap ℂ S) _
  have hh : algebraMap ℂ S (1 / 2) * algebraMap ℂ S (1 / 2) =
      algebraMap ℂ S (1 / 4) := by
    calc
      _ = algebraMap ℂ S ((1 / 2) * (1 / 2)) :=
        ((algebraMap ℂ S).map_mul _ _).symm
      _ = _ := by congr 1 <;> norm_num
  have hi' : (algebraMap ℂ S (Complex.I / 2)) ^ 2 =
      -(algebraMap ℂ S (1 / 4)) := by simpa [pow_two] using! hi
  have hh' : (algebraMap ℂ S (1 / 2)) ^ 2 =
      algebraMap ℂ S (1 / 4) := by simpa [pow_two] using! hh
  ring_nf
  have hi'' : (algebraMap ℂ S (Complex.I * (1 / 2))) ^ 2 =
      -(algebraMap ℂ S (1 / 4)) := by
    simpa [div_eq_mul_inv, one_mul] using! hi'
  rw [hi'', hh']
  have hquarter : algebraMap ℂ S (1 / 4) * (4 : S) = 1 := by
    rw [show (4 : S) = algebraMap ℂ S (4 : ℂ) by rfl, ← map_mul]
    norm_num
  calc
    _ = (algebraMap ℂ S (1 / 4) * 4) * (U * V) := by ring
    _ = U * V := by rw [hquarter, one_mul]

noncomputable def splitMatrixUnit : Matrix.GeneralLinearGroup (Fin 2) S :=
  Matrix.GeneralLinearGroup.mk'' splitMatrix (by
    rw [splitMatrix_det]
    exact (torusCharacter_isUnit 2 firstWeight).mul
      (torusCharacter_isUnit 2 secondWeight))

noncomputable def ambientToSplit :
    GeneralLinearCoordinate.Coordinate (Fin 2) ℂ →ₐ[ℂ] S :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℂ splitMatrixUnit

@[simp] theorem ambientToSplit_entry (i j : Fin 2) :
    ambientToSplit (GeneralLinearCoordinate.entry (Fin 2) ℂ i j) = splitMatrix i j :=
  GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℂ splitMatrixUnit i j

theorem ambientToSplit_shape {x} (hx : x ∈ shapeIdeal ℂ) : ambientToSplit x = 0 := by
  have hle : shapeIdeal ℂ ≤ RingHom.ker ambientToSplit.toRingHom := by
    rw [shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change ambientToSplit (diagonalRelation ℂ) = 0
      rw [diagonalRelation, map_sub, ambientToSplit_entry, ambientToSplit_entry]
      simp [splitMatrix]
    · change ambientToSplit (offDiagonalRelation ℂ) = 0
      rw [offDiagonalRelation, map_add, ambientToSplit_entry, ambientToSplit_entry]
      simp [splitMatrix]
      ring
  exact hle hx

noncomputable def toSplit : A →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ (shapeIdeal ℂ) ambientToSplit (fun _ hx => ambientToSplit_shape hx)

@[simp] theorem toSplit_mk (x : GeneralLinearCoordinate.Coordinate (Fin 2) ℂ) :
    toSplit (q x) = ambientToSplit x := rfl

noncomputable def a : A := q (GeneralLinearCoordinate.entry (Fin 2) ℂ 0 0)
noncomputable def b : A := q (GeneralLinearCoordinate.entry (Fin 2) ℂ 1 0)
noncomputable def eigenU : A := a + Complex.I • b
noncomputable def eigenV : A := a - Complex.I • b

theorem q_diag : q (GeneralLinearCoordinate.entry (Fin 2) ℂ 0 0) =
    q (GeneralLinearCoordinate.entry (Fin 2) ℂ 1 1) := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (diagonalRelation_mem ℂ)
  change q (diagonalRelation ℂ) = 0 at h
  -- Mathlib v4.31: `simp` no longer pushes `q` through the relation.
  rw [diagonalRelation, map_sub, sub_eq_zero] at h
  exact h

theorem q_off : q (GeneralLinearCoordinate.entry (Fin 2) ℂ 0 1) =
    -q (GeneralLinearCoordinate.entry (Fin 2) ℂ 1 0) := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (offDiagonalRelation_mem ℂ)
  change q (offDiagonalRelation ℂ) = 0 at h
  rw [offDiagonalRelation, map_add, add_eq_zero_iff_eq_neg] at h
  exact h

theorem eigen_mul : eigenU * eigenV =
    q (algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℂ)
      (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ)
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℂ)) := by
  rw [GeneralLinearCoordinate.universalDeterminant,
    GeneralLinearCoordinate.universalMatrix, Matrix.det_fin_two]
  simp only [Matrix.mvPolynomialX_apply]
  simp only [map_sub, map_mul]
  have hdiag := q_diag
  have hoff := q_off
  simp only [GeneralLinearCoordinate.entry] at hdiag hoff
  simp only [a, b, eigenU, eigenV, Algebra.smul_def,
    GeneralLinearCoordinate.entry]
  rw [hdiag, hoff]
  have hI : algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hI' : (algebraMap ℂ A Complex.I) ^ 2 = -1 := by
    simpa [pow_two] using! hI
  ring_nf
  rw [hI']
  ring

noncomputable def detUnit : Aˣ :=
  Units.map q.toRingHom
    (Matrix.GeneralLinearGroup.det
      (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℂ))

theorem detUnit_val : (detUnit : A) =
    q (algebraMap (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) ℂ)
      (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ)
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) ℂ)) := by
  change q (Matrix.det
    (GeneralLinearCoordinate.matrixOfPoint (Fin 2) ℂ
      (AlgHom.id ℂ (GeneralLinearCoordinate.Coordinate (Fin 2) ℂ)))) = _
  rw [GeneralLinearCoordinate.det_matrixOfPoint]
  rfl

theorem eigenU_isUnit : IsUnit eigenU := by
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨eigenV * (↑(detUnit⁻¹) : A), ?_⟩
  calc
    eigenV * (↑(detUnit⁻¹) : A) * eigenU =
        (eigenU * eigenV) * (↑(detUnit⁻¹) : A) := by ring
    _ = 1 := by rw [eigen_mul, ← detUnit_val]; simp

theorem eigenV_isUnit : IsUnit eigenV := by
  apply isUnit_iff_exists_inv'.mpr
  refine ⟨eigenU * (↑(detUnit⁻¹) : A), ?_⟩
  calc
    eigenU * (↑(detUnit⁻¹) : A) * eigenV =
        (eigenU * eigenV) * (↑(detUnit⁻¹) : A) := by ring
    _ = 1 := by rw [eigen_mul, ← detUnit_val]; simp

noncomputable def eigenUUnit : Aˣ := eigenU_isUnit.unit
noncomputable def eigenVUnit : Aˣ := eigenV_isUnit.unit

@[simp] theorem eigenUUnit_val : (eigenUUnit : A) = eigenU := IsUnit.unit_spec _
@[simp] theorem eigenVUnit_val : (eigenVUnit : A) = eigenV := IsUnit.unit_spec _

noncomputable def evalU : L →ₐ[ℂ] A where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap ℂ A) eigenUUnit
  commutes' z := LaurentPolynomial.eval₂_C (algebraMap ℂ A) eigenUUnit z

noncomputable def evalV : L →ₐ[ℂ] A where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap ℂ A) eigenVUnit
  commutes' z := LaurentPolynomial.eval₂_C (algebraMap ℂ A) eigenVUnit z

noncomputable def evalVOne : (splitTorus ℂ 1).Coord →ₐ[ℂ] A :=
  evalV.comp (splitTorusOneEquiv ℂ).toAlgEquiv.toAlgHom

noncomputable def fromSplit : S →ₐ[ℂ] A :=
  Algebra.TensorProduct.lift evalU evalVOne (fun _ _ => Commute.all _ _)

@[simp] theorem evalU_T : evalU (LaurentPolynomial.T 1) = eigenU := by
  change LaurentPolynomial.eval₂ (algebraMap ℂ A) eigenUUnit
    (LaurentPolynomial.T 1) = _
  simpa using! LaurentPolynomial.eval₂_T (algebraMap ℂ A) eigenUUnit (1 : ℤ)

@[simp] theorem evalV_T : evalV (LaurentPolynomial.T 1) = eigenV := by
  change LaurentPolynomial.eval₂ (algebraMap ℂ A) eigenVUnit
    (LaurentPolynomial.T 1) = _
  simpa using! LaurentPolynomial.eval₂_T (algebraMap ℂ A) eigenVUnit (1 : ℤ)

@[simp] theorem fromSplit_U : fromSplit U = eigenU := by
  change fromSplit ((LaurentPolynomial.T 1 : L) ⊗ₜ[ℂ]
    ((LaurentPolynomial.T 0 : L) ⊗ₜ[ℂ] (1 : ℂ))) = _
  change (Algebra.TensorProduct.lift evalU evalVOne (fun _ _ => Commute.all _ _))
    ((LaurentPolynomial.T 1 : L) ⊗ₜ[ℂ]
      ((LaurentPolynomial.T 0 : L) ⊗ₜ[ℂ] (1 : ℂ))) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change evalU (LaurentPolynomial.T 1) *
    evalV (splitTorusOneEquiv ℂ (1 ⊗ₜ[ℂ] (1 : ℂ))) = _
  rw [splitTorusOneEquiv_tmul]
  rw [evalU_T]
  -- Mathlib v4.31: `simp` no longer rewrites `evalV 1`.
  rw [one_smul, map_one, mul_one]

@[simp] theorem fromSplit_V : fromSplit V = eigenV := by
  change fromSplit ((LaurentPolynomial.T 0 : L) ⊗ₜ[ℂ]
    ((LaurentPolynomial.T 1 : L) ⊗ₜ[ℂ] (1 : ℂ))) = _
  change (Algebra.TensorProduct.lift evalU evalVOne (fun _ _ => Commute.all _ _))
    ((LaurentPolynomial.T 0 : L) ⊗ₜ[ℂ]
      ((LaurentPolynomial.T 1 : L) ⊗ₜ[ℂ] (1 : ℂ))) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change evalU (LaurentPolynomial.T 0) *
    evalV (splitTorusOneEquiv ℂ
      ((LaurentPolynomial.T 1 : L) ⊗ₜ[ℂ] (1 : ℂ))) = _
  rw [splitTorusOneEquiv_tmul]
  simp only [one_smul]
  rw [evalV_T]
  -- Mathlib v4.31: `simp` no longer rewrites `evalU 1`.
  rw [LaurentPolynomial.T_zero, map_one, one_mul]

theorem algebraMap_half_mul_two :
    algebraMap ℂ A (1 / 2) * (2 : A) = 1 := by
  calc
    algebraMap ℂ A (1 / 2) * (2 : A) =
        algebraMap ℂ A (1 / 2) * algebraMap ℂ A (2 : ℂ) := by
          rw [map_ofNat]
    _ = algebraMap ℂ A ((1 / 2) * 2) := ((algebraMap ℂ A).map_mul _ _).symm
    _ = 1 := by norm_num

theorem fromSplit_splitMatrix_00 :
    fromSplit (splitMatrix 0 0) =
      q (GeneralLinearCoordinate.entry (Fin 2) ℂ 0 0) := by
  change fromSplit (algebraMap ℂ S (1 / 2) * (U + V)) = a
  rw [map_mul, map_add, fromSplit_U, fromSplit_V, fromSplit.commutes]
  simp only [eigenU, eigenV]
  calc
    algebraMap ℂ A (1 / 2) *
        ((a + Complex.I • b) + (a - Complex.I • b)) =
      (algebraMap ℂ A (1 / 2) * 2) * a := by ring
    _ = a := by rw [algebraMap_half_mul_two, one_mul]

theorem fromSplit_splitMatrix_01 :
    fromSplit (splitMatrix 0 1) =
      q (GeneralLinearCoordinate.entry (Fin 2) ℂ 0 1) := by
  change fromSplit (algebraMap ℂ S (Complex.I / 2) * (U - V)) = _
  rw [map_mul, map_sub, fromSplit_U, fromSplit_V, fromSplit.commutes]
  have hI : algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  rw [q_off]
  simp only [eigenU, eigenV, Algebra.smul_def]
  calc
    algebraMap ℂ A (Complex.I / 2) *
        ((a + algebraMap ℂ A Complex.I * b) -
          (a - algebraMap ℂ A Complex.I * b)) =
        (algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I) * b := by
          rw [show (Complex.I / 2 : ℂ) = Complex.I * (1 / 2) by ring, map_mul]
          calc
            _ = (algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I) *
                (algebraMap ℂ A (1 / 2) * 2) * b := by ring
            _ = _ := by rw [algebraMap_half_mul_two, mul_one]
    _ = -b := by rw [hI, neg_one_mul]

theorem fromSplit_splitMatrix_10 :
    fromSplit (splitMatrix 1 0) =
      q (GeneralLinearCoordinate.entry (Fin 2) ℂ 1 0) := by
  change fromSplit (-(algebraMap ℂ S (Complex.I / 2)) * (U - V)) = b
  rw [map_mul, map_neg, map_sub, fromSplit_U, fromSplit_V, fromSplit.commutes]
  have hI : algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  simp only [eigenU, eigenV, Algebra.smul_def]
  calc
    -algebraMap ℂ A (Complex.I / 2) *
        ((a + algebraMap ℂ A Complex.I * b) -
          (a - algebraMap ℂ A Complex.I * b)) =
        -(algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I) * b := by
          rw [show (Complex.I / 2 : ℂ) = Complex.I * (1 / 2) by ring, map_mul]
          calc
            _ = -(algebraMap ℂ A Complex.I * algebraMap ℂ A Complex.I) *
                (algebraMap ℂ A (1 / 2) * 2) * b := by ring
            _ = _ := by rw [algebraMap_half_mul_two, mul_one]
    _ = b := by rw [hI]; ring

theorem fromSplit_splitMatrix_11 :
    fromSplit (splitMatrix 1 1) =
      q (GeneralLinearCoordinate.entry (Fin 2) ℂ 1 1) := by
  change fromSplit (algebraMap ℂ S (1 / 2) * (U + V)) = _
  rw [map_mul, map_add, fromSplit_U, fromSplit_V, fromSplit.commutes]
  rw [← q_diag]
  change algebraMap ℂ A (1 / 2) * (eigenU + eigenV) = a
  simp only [eigenU, eigenV]
  calc
    algebraMap ℂ A (1 / 2) *
        ((a + Complex.I • b) + (a - Complex.I • b)) =
      (algebraMap ℂ A (1 / 2) * 2) * a := by ring
    _ = a := by rw [algebraMap_half_mul_two, one_mul]

theorem fromSplit_splitMatrix_entry (i j : Fin 2) :
    fromSplit (splitMatrix i j) =
      q (GeneralLinearCoordinate.entry (Fin 2) ℂ i j) := by
  fin_cases i <;> fin_cases j
  · exact fromSplit_splitMatrix_00
  · exact fromSplit_splitMatrix_01
  · exact fromSplit_splitMatrix_10
  · exact fromSplit_splitMatrix_11

theorem fromSplit_toSplit : fromSplit.comp toSplit = AlgHom.id ℂ A := by
  apply (AlgHom.cancel_right (f := q) Ideal.Quotient.mk_surjective).mp
  apply GeneralLinearCoordinate.algHom_ext_entry (Fin 2) ℂ
  intro i j
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  fin_cases i <;> fin_cases j <;>
    rw [toSplit_mk, ambientToSplit_entry, fromSplit_splitMatrix_entry]

theorem laurent_algHom_ext_T {B : Type*} [CommRing B] [Algebra ℂ B]
    {f g : L →ₐ[ℂ] B}
    (hT : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
  apply Polynomial.ringHom_ext
  · intro z
    simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using! f.commutes z |>.trans (g.commutes z).symm
  · simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using! hT

noncomputable def secondLaurentToSplit : L →ₐ[ℂ] S :=
  (Algebra.TensorProduct.includeRight : (splitTorus ℂ 1).Coord →ₐ[ℂ] S).comp
    (splitTorusOneEquiv ℂ).symm.toAlgEquiv.toAlgHom

theorem split_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B]
    {f g : S →ₐ[ℂ] B} (hU : f U = g U) (hV : f V = g V) : f = g := by
  have hleft : f.comp (Algebra.TensorProduct.includeLeft : L →ₐ[ℂ] S) =
      g.comp (Algebra.TensorProduct.includeLeft : L →ₐ[ℂ] S) := by
    apply laurent_algHom_ext_T
    simpa [U, torusCharacter, firstWeight]
  have hright : f.comp secondLaurentToSplit = g.comp secondLaurentToSplit := by
    apply laurent_algHom_ext_T
    simpa [V, secondLaurentToSplit, torusCharacter, secondWeight]
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
      let l : L := splitTorusOneEquiv ℂ y
      have hyl : (splitTorusOneEquiv ℂ).symm l = y :=
        (splitTorusOneEquiv ℂ).symm_apply_apply y
      rw [← hyl]
      -- Mathlib Dec 2026: the two factors are written as pure tensors.
      let xl : S := x ⊗ₜ[ℂ] (1 : (splitTorus ℂ 1).Coord)
      let yr : S := (1 : L) ⊗ₜ[ℂ] (splitTorusOneEquiv ℂ).symm l
      have htensor : x ⊗ₜ[ℂ] (splitTorusOneEquiv ℂ).symm l =
          xl * yr := by
        simp only [xl, yr]
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hxl : xl = (Algebra.TensorProduct.includeLeft : L →ₐ[ℂ] S) x := rfl
      have hsecond :
          yr = secondLaurentToSplit l := rfl
      rw [htensor, map_mul, map_mul, hsecond, hxl]
      exact congrArg₂ (· * ·) (AlgHom.congr_fun hleft x)
        (AlgHom.congr_fun hright l)

@[simp] theorem toSplit_a : toSplit a =
    algebraMap ℂ S (1 / 2) * (U + V) := by
  rw [a, toSplit_mk, ambientToSplit_entry]
  rfl

@[simp] theorem toSplit_b : toSplit b =
    -(algebraMap ℂ S (Complex.I / 2)) * (U - V) := by
  rw [b, toSplit_mk, ambientToSplit_entry]
  rfl

theorem toSplit_eigenU : toSplit eigenU = U := by
  rw [eigenU, map_add, map_smul, toSplit_a, toSplit_b]
  have hI : algebraMap ℂ S Complex.I * algebraMap ℂ S Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hI' : (algebraMap ℂ S Complex.I) ^ 2 = -1 := by
    simpa [pow_two] using! hI
  have hhalf : algebraMap ℂ S (1 / 2) * (2 : S) = 1 := by
    calc
      _ = algebraMap ℂ S (1 / 2) * algebraMap ℂ S (2 : ℂ) := by rw [map_ofNat]
      _ = algebraMap ℂ S ((1 / 2) * 2) := ((algebraMap ℂ S).map_mul _ _).symm
      _ = 1 := by norm_num
  rw [show algebraMap ℂ S (Complex.I / 2) =
      algebraMap ℂ S Complex.I * algebraMap ℂ S (1 / 2) by
    rw [← map_mul]; congr 1 <;> ring]
  rw [Algebra.smul_def]
  change algebraMap ℂ S (1 / 2) * (U + V) +
      algebraMap ℂ S Complex.I *
        (-(algebraMap ℂ S Complex.I * algebraMap ℂ S (1 / 2)) * (U - V)) = U
  calc
    algebraMap ℂ S (1 / 2) * (U + V) +
        algebraMap ℂ S Complex.I *
          (-(algebraMap ℂ S Complex.I * algebraMap ℂ S (1 / 2)) * (U - V)) =
      (algebraMap ℂ S (1 / 2) * 2) * U := by
        ring_nf
        rw [hI']
        ring
    _ = U := by rw [hhalf, one_mul]

theorem toSplit_eigenV : toSplit eigenV = V := by
  rw [eigenV, map_sub, map_smul, toSplit_a, toSplit_b]
  have hI : algebraMap ℂ S Complex.I * algebraMap ℂ S Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hI' : (algebraMap ℂ S Complex.I) ^ 2 = -1 := by
    simpa [pow_two] using! hI
  have hhalf : algebraMap ℂ S (1 / 2) * (2 : S) = 1 := by
    calc
      _ = algebraMap ℂ S (1 / 2) * algebraMap ℂ S (2 : ℂ) := by rw [map_ofNat]
      _ = algebraMap ℂ S ((1 / 2) * 2) := ((algebraMap ℂ S).map_mul _ _).symm
      _ = 1 := by norm_num
  rw [show algebraMap ℂ S (Complex.I / 2) =
      algebraMap ℂ S Complex.I * algebraMap ℂ S (1 / 2) by
    rw [← map_mul]; congr 1 <;> ring]
  rw [Algebra.smul_def]
  change algebraMap ℂ S (1 / 2) * (U + V) -
      algebraMap ℂ S Complex.I *
        (-(algebraMap ℂ S Complex.I * algebraMap ℂ S (1 / 2)) * (U - V)) = V
  calc
    algebraMap ℂ S (1 / 2) * (U + V) -
        algebraMap ℂ S Complex.I *
          (-(algebraMap ℂ S Complex.I * algebraMap ℂ S (1 / 2)) * (U - V)) =
      (algebraMap ℂ S (1 / 2) * 2) * V := by
        ring_nf
        rw [hI']
        ring
    _ = V := by rw [hhalf, one_mul]

theorem toSplit_fromSplit : toSplit.comp fromSplit = AlgHom.id ℂ S := by
  apply split_algHom_ext
  · rw [AlgHom.comp_apply, AlgHom.id_apply, fromSplit_U, toSplit_eigenU]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, fromSplit_V, toSplit_eigenV]

noncomputable def directAlgEquiv : A ≃ₐ[ℂ] S :=
  AlgEquiv.ofAlgHom toSplit fromSplit toSplit_fromSplit fromSplit_toSplit

theorem counit_q_entry (i j : Fin 2) :
    Coalgebra.counit (R := ℂ)
        (q (GeneralLinearCoordinate.entry (Fin 2) ℂ i j)) =
      if i = j then 1 else 0 := by
  change (ComplexMultiplicationTorus.shapeHopfIdeal ℂ).counitQuot
      ((ComplexMultiplicationTorus.shapeHopfIdeal ℂ).mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 2) ℂ i j)) = _
  rw [HopfIdeal.counitQuot_mk,
    show Coalgebra.counit (R := ℂ)
        (GeneralLinearCoordinate.entry (Fin 2) ℂ i j) =
          if i = j then 1 else 0 from
      GeneralLinearCoordinate.counitAlgHom_entry (Fin 2) ℂ i j]

theorem counit_eigenU : Coalgebra.counit (R := ℂ) eigenU = 1 := by
  rw [eigenU, map_add, map_smul, a, b, counit_q_entry, counit_q_entry]
  norm_num

theorem counit_eigenV : Coalgebra.counit (R := ℂ) eigenV = 1 := by
  rw [eigenV, map_sub, map_smul, a, b, counit_q_entry, counit_q_entry]
  norm_num

theorem comul_q_entry (i j : Fin 2) :
    Coalgebra.comul (R := ℂ)
        (q (GeneralLinearCoordinate.entry (Fin 2) ℂ i j)) =
      ∑ r, q (GeneralLinearCoordinate.entry (Fin 2) ℂ i r) ⊗ₜ[ℂ]
        q (GeneralLinearCoordinate.entry (Fin 2) ℂ r j) := by
  change (ComplexMultiplicationTorus.shapeHopfIdeal ℂ).comulQuot
      ((ComplexMultiplicationTorus.shapeHopfIdeal ℂ).mkAlgHom
        (GeneralLinearCoordinate.entry (Fin 2) ℂ i j)) = _
  rw [HopfIdeal.comulQuot_mk]
  change TensorProduct.map
      (ComplexMultiplicationTorus.shapeHopfIdeal ℂ).mkLin
      (ComplexMultiplicationTorus.shapeHopfIdeal ℂ).mkLin
      (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℂ
        (GeneralLinearCoordinate.entry (Fin 2) ℂ i j)) = _
  rw [GeneralLinearCoordinate.comulAlgHom_entry]
  rfl

theorem comul_a : Coalgebra.comul (R := ℂ) a =
    a ⊗ₜ[ℂ] a - b ⊗ₜ[ℂ] b := by
  rw [a, comul_q_entry]
  simp only [Fin.sum_univ_two]
  rw [q_off, q_diag]
  simp only [b, TensorProduct.neg_tmul, sub_eq_add_neg]

theorem comul_b : Coalgebra.comul (R := ℂ) b =
    b ⊗ₜ[ℂ] a + a ⊗ₜ[ℂ] b := by
  rw [b, comul_q_entry]
  simp only [Fin.sum_univ_two]
  rw [← q_diag]
  simp only [a, b]

theorem comul_eigenU : Coalgebra.comul (R := ℂ) eigenU =
    eigenU ⊗ₜ[ℂ] eigenU := by
  have hleft (x y : A) : (Complex.I • x) ⊗ₜ[ℂ] y =
      Complex.I • (x ⊗ₜ[ℂ] y) :=
    (TensorProduct.smul_tmul' Complex.I x y).symm
  have hright (x y : A) : x ⊗ₜ[ℂ] (Complex.I • y) =
      Complex.I • (x ⊗ₜ[ℂ] y) := by
    rw [TensorProduct.tmul_smul]
  have hboth (x y : A) : (Complex.I • x) ⊗ₜ[ℂ] (Complex.I • y) =
      -(x ⊗ₜ[ℂ] y) := by
    calc
      _ = x ⊗ₜ[ℂ] (Complex.I • (Complex.I • y)) :=
        TensorProduct.smul_tmul Complex.I x (Complex.I • y)
      _ = x ⊗ₜ[ℂ] ((-1 : ℂ) • y) := by
        rw [smul_smul, Complex.I_mul_I]
      _ = -(x ⊗ₜ[ℂ] y) := by
        rw [TensorProduct.tmul_smul, neg_one_smul]
  rw [eigenU, map_add, map_smul, comul_a, comul_b]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
  rw [hleft, hright, hboth]
  module

theorem comul_eigenV : Coalgebra.comul (R := ℂ) eigenV =
    eigenV ⊗ₜ[ℂ] eigenV := by
  have hleft (x y : A) : (Complex.I • x) ⊗ₜ[ℂ] y =
      Complex.I • (x ⊗ₜ[ℂ] y) :=
    (TensorProduct.smul_tmul' Complex.I x y).symm
  have hright (x y : A) : x ⊗ₜ[ℂ] (Complex.I • y) =
      Complex.I • (x ⊗ₜ[ℂ] y) := by
    rw [TensorProduct.tmul_smul]
  have hboth (x y : A) : (Complex.I • x) ⊗ₜ[ℂ] (Complex.I • y) =
      -(x ⊗ₜ[ℂ] y) := by
    calc
      _ = x ⊗ₜ[ℂ] (Complex.I • (Complex.I • y)) :=
        TensorProduct.smul_tmul Complex.I x (Complex.I • y)
      _ = x ⊗ₜ[ℂ] ((-1 : ℂ) • y) := by
        rw [smul_smul, Complex.I_mul_I]
      _ = -(x ⊗ₜ[ℂ] y) := by
        rw [TensorProduct.tmul_smul, neg_one_smul]
  rw [eigenV, map_sub, map_smul, comul_a, comul_b]
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  rw [hleft, hright, hboth]
  module

theorem fromSplit_counit :
    (Bialgebra.counitAlgHom ℂ A).comp fromSplit =
      Bialgebra.counitAlgHom ℂ S := by
  apply split_algHom_ext
  · rw [AlgHom.comp_apply, fromSplit_U]
    change Coalgebra.counit (R := ℂ) eigenU =
      Coalgebra.counit (R := ℂ) (torusCharacter ℂ 2 firstWeight)
    rw [counit_eigenU, GL2SplitReductive.torusCharacter_counit]
  · rw [AlgHom.comp_apply, fromSplit_V]
    change Coalgebra.counit (R := ℂ) eigenV =
      Coalgebra.counit (R := ℂ) (torusCharacter ℂ 2 secondWeight)
    rw [counit_eigenV, GL2SplitReductive.torusCharacter_counit]

theorem fromSplit_comul :
    (Algebra.TensorProduct.map fromSplit fromSplit).comp
        (Bialgebra.comulAlgHom ℂ S) =
      (Bialgebra.comulAlgHom ℂ A).comp fromSplit := by
  apply split_algHom_ext
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, fromSplit_U]
    change (Algebra.TensorProduct.map fromSplit fromSplit)
        (Coalgebra.comul (R := ℂ) (torusCharacter ℂ 2 firstWeight)) =
          Coalgebra.comul (R := ℂ) eigenU
    rw [GL2SplitReductive.torusCharacter_comul,
      Algebra.TensorProduct.map_tmul]
    change fromSplit U ⊗ₜ[ℂ] fromSplit U = Coalgebra.comul (R := ℂ) eigenU
    rw [fromSplit_U, comul_eigenU]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, fromSplit_V]
    change (Algebra.TensorProduct.map fromSplit fromSplit)
        (Coalgebra.comul (R := ℂ) (torusCharacter ℂ 2 secondWeight)) =
          Coalgebra.comul (R := ℂ) eigenV
    rw [GL2SplitReductive.torusCharacter_comul,
      Algebra.TensorProduct.map_tmul]
    change fromSplit V ⊗ₜ[ℂ] fromSplit V = Coalgebra.comul (R := ℂ) eigenV
    rw [fromSplit_V, comul_eigenV]

noncomputable def fromSplitBialg : S →ₐc[ℂ] A :=
  BialgHom.ofAlgHom fromSplit fromSplit_counit fromSplit_comul

noncomputable def directBialgEquiv : A ≃ₐc[ℂ] S :=
  (BialgEquiv.ofBijective fromSplitBialg directAlgEquiv.symm.bijective).symm

noncomputable abbrev complexClosedSubgroup :=
  (ComplexMultiplicationTorus.closedSubgroup ℚ).baseChange ℂ

noncomputable abbrev complexTorus := complexClosedSubgroup.toAffineGroup

noncomputable def ambientBaseChangeEquiv :
    (ComplexMultiplicationTorus.ambientGroup ℚ).baseChange ℂ |>.Coord ≃ₐc[ℂ]
      (ComplexMultiplicationTorus.ambientGroup ℂ).Coord :=
  GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℂ

theorem ambientBaseChangeEquiv_diagonalRelation :
    ambientBaseChangeEquiv
        ((1 : ℂ) ⊗ₜ[ℚ] ComplexMultiplicationTorus.diagonalRelation ℚ) =
      ComplexMultiplicationTorus.diagonalRelation ℂ := by
  rw [ComplexMultiplicationTorus.diagonalRelation,
    TensorProduct.tmul_sub, map_sub]
  change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℂ)
        ((1 : ℂ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 0 0) -
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℂ)
        ((1 : ℂ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 1 1) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry,
    GeneralLinearCoordinate.coordinateMap_entry]
  simp
  rfl

theorem ambientBaseChangeEquiv_offDiagonalRelation :
    ambientBaseChangeEquiv
        ((1 : ℂ) ⊗ₜ[ℚ] ComplexMultiplicationTorus.offDiagonalRelation ℚ) =
      ComplexMultiplicationTorus.offDiagonalRelation ℂ := by
  rw [ComplexMultiplicationTorus.offDiagonalRelation,
    TensorProduct.tmul_add, map_add]
  change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℂ)
        ((1 : ℂ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 0 1) +
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℂ)
        ((1 : ℂ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 1 0) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry,
    GeneralLinearCoordinate.coordinateMap_entry]
  simp
  rfl

theorem ambientBaseChangeEquiv_shapeIdeal :
    Ideal.map (RingHomClass.toRingHom ambientBaseChangeEquiv.toAlgEquiv.toAlgHom)
      complexClosedSubgroup.ideal.toIdeal =
        ComplexMultiplicationTorus.shapeIdeal ℂ := by
  rw [AffineGroupHopf.ClosedSubgroup.baseChange_ideal,
    HopfIdeal.baseChange_toIdeal]
  change Ideal.map (RingHomClass.toRingHom ambientBaseChangeEquiv.toAlgEquiv.toAlgHom)
      (Ideal.map
        (Algebra.TensorProduct.includeRight :
          (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
            ((ComplexMultiplicationTorus.ambientGroup ℚ).baseChange ℂ).Coord).toRingHom
        (ComplexMultiplicationTorus.shapeIdeal ℚ)) =
      ComplexMultiplicationTorus.shapeIdeal ℂ
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change ambientBaseChangeEquiv
          ((1 : ℂ) ⊗ₜ[ℚ] ComplexMultiplicationTorus.diagonalRelation ℚ) ∈
            ComplexMultiplicationTorus.shapeIdeal ℂ
      rw [ambientBaseChangeEquiv_diagonalRelation]
      exact ComplexMultiplicationTorus.diagonalRelation_mem ℂ
    · change ambientBaseChangeEquiv
          ((1 : ℂ) ⊗ₜ[ℚ] ComplexMultiplicationTorus.offDiagonalRelation ℚ) ∈
            ComplexMultiplicationTorus.shapeIdeal ℂ
      rw [ambientBaseChangeEquiv_offDiagonalRelation]
      exact ComplexMultiplicationTorus.offDiagonalRelation_mem ℂ
  · rw [ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · have hmem := Ideal.mem_map_of_mem (RingHomClass.toRingHom ambientBaseChangeEquiv.toAlgEquiv.toAlgHom)
          (Ideal.mem_map_of_mem
            (Algebra.TensorProduct.includeRight :
              (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
                ((ComplexMultiplicationTorus.ambientGroup ℚ).baseChange ℂ).Coord).toRingHom
            (ComplexMultiplicationTorus.diagonalRelation_mem ℚ))
      rw [← ambientBaseChangeEquiv_diagonalRelation]
      exact hmem
    · have hmem := Ideal.mem_map_of_mem (RingHomClass.toRingHom ambientBaseChangeEquiv.toAlgEquiv.toAlgHom)
          (Ideal.mem_map_of_mem
            (Algebra.TensorProduct.includeRight :
              (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
                ((ComplexMultiplicationTorus.ambientGroup ℚ).baseChange ℂ).Coord).toRingHom
            (ComplexMultiplicationTorus.offDiagonalRelation_mem ℚ))
      rw [← ambientBaseChangeEquiv_offDiagonalRelation]
      exact hmem

theorem transport_complexClosedSubgroup :
    AffineGroupHopf.ClosedSubgroup.transport ambientBaseChangeEquiv
        complexClosedSubgroup =
      ComplexMultiplicationTorus.closedSubgroup ℂ := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  exact ambientBaseChangeEquiv_shapeIdeal

noncomputable def complexTorusToDirectBialgEquiv :
    complexTorus.Coord ≃ₐc[ℂ] A := by
  change complexClosedSubgroup.toAffineGroup.Coord ≃ₐc[ℂ]
    (ComplexMultiplicationTorus.closedSubgroup ℂ).toAffineGroup.Coord
  rw [← transport_complexClosedSubgroup]
  exact AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
    complexClosedSubgroup ambientBaseChangeEquiv

noncomputable def rationalTorusComplexSplitting :
    ((ModularCurveCMSpecialPair.rationalTorus).baseChange ℂ).Coord ≃ₐc[ℂ] S :=
  (AffineGroupHopf.ClosedSubgroup.baseChangeQuotBialgEquiv
      (ComplexMultiplicationTorus.closedSubgroup ℚ) ℂ).trans
    (complexTorusToDirectBialgEquiv.trans directBialgEquiv)

end VasiuICM.CMDirectTorusSplit
