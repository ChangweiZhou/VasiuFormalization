import RequestProject.Vasiu.StandardModularIntegralA1Presentation

namespace VasiuICM
namespace StandardModularIntegralGL2BigCell

open scoped TensorProduct

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

abbrev C := GeneralLinearCoordinate.Coordinate (Fin 2) R
abbrev P := GeneralLinearCoordinate.MatrixPolynomial (Fin 2) R

noncomputable def upperLeft : C R :=
  GeneralLinearCoordinate.entry (Fin 2) R 0 0

abbrev L := Localization.Away (upperLeft R)

noncomputable local instance localizationScalarTower :
    IsScalarTower R (C R) (L R) :=
  OreLocalization.instIsScalarTower

abbrev BC :=
  Polynomial R ⊗[R] ((splitTorus R 2).Coord ⊗[R] Polynomial R)

theorem upperLeft_ne_zero : upperLeft R ≠ 0 := by
  intro h
  change GeneralLinearCoordinate.entry (Fin 2) R 0 0 = 0 at h
  have h' := congrArg (GL2SplitReductive.coordinateToFraction (R := R)) h
  rw [GL2SplitReductive.coordinateToFraction_entry, map_zero] at h'
  exact GL2SplitReductive.matrixVariable_zero_zero_ne_zero h'

noncomputable def firstTorusToBC : (splitTorus R 2).Coord →ₐ[R] BC R :=
  (Algebra.TensorProduct.includeRight :
    ((splitTorus R 2).Coord ⊗[R] Polynomial R) →ₐ[R] BC R).comp
      (Algebra.TensorProduct.includeLeft :
        (splitTorus R 2).Coord →ₐ[R]
          ((splitTorus R 2).Coord ⊗[R] Polynomial R))

theorem bigCellPullback_upperLeft :
    GL2SplitReductive.bigCellPullback (R := R) (upperLeft R) =
      firstTorusToBC R (torusCharacter R 2 GL2SplitReductive.firstWeight) := by
  rw [upperLeft, GL2SplitReductive.bigCellPullback_entry_zero_zero]
  rfl

theorem bigCellPullback_upperLeft_isUnit :
    IsUnit (GL2SplitReductive.bigCellPullback (R := R) (upperLeft R)) := by
  rw [bigCellPullback_upperLeft]
  exact IsUnit.map (firstTorusToBC R).toRingHom
    (GL2SplitReductive.torusCharacter_isUnit 2 GL2SplitReductive.firstWeight)

theorem bigCellPullback_mapsToUnits
    (y : Submonoid.powers (upperLeft R)) :
    IsUnit (GL2SplitReductive.bigCellPullback (R := R) (y : C R)) := by
  rcases y with ⟨_, n, rfl⟩
  change IsUnit
    (GL2SplitReductive.bigCellPullback (R := R) ((upperLeft R) ^ n))
  have hmap :
      GL2SplitReductive.bigCellPullback (R := R) ((upperLeft R) ^ n) =
        (GL2SplitReductive.bigCellPullback (R := R) (upperLeft R)) ^ n :=
    (GL2SplitReductive.bigCellPullback (R := R)).map_pow (upperLeft R) n
  rw [hmap]
  exact (bigCellPullback_upperLeft_isUnit R).pow n

noncomputable def forward : L R →ₐ[R] BC R :=
  IsLocalization.liftAlgHom (A := R) (R := C R)
    (M := Submonoid.powers (upperLeft R)) (S := L R) (P := BC R)
    (f := GL2SplitReductive.bigCellPullback (R := R))
    (bigCellPullback_mapsToUnits R)

@[simp] theorem forward_algebraMap (x : C R) :
    forward R (algebraMap (C R) (L R) x) =
      GL2SplitReductive.bigCellPullback (R := R) x := by
  change IsLocalization.lift (bigCellPullback_mapsToUnits R)
      (algebraMap (C R) (L R) x) = _
  exact IsLocalization.lift_eq (bigCellPullback_mapsToUnits R) x

noncomputable def upperLeftUnit : (L R)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (upperLeft R)).unit

@[simp] theorem upperLeftUnit_val : (upperLeftUnit R : L R) =
    algebraMap (C R) (L R) (upperLeft R) :=
  IsUnit.unit_spec _

noncomputable def determinantElement : C R :=
  algebraMap (P R) (C R)
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) R)

noncomputable def determinantUnit : (C R)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (GeneralLinearCoordinate.universalDeterminant (Fin 2) R)).unit

@[simp] theorem determinantUnit_val : (determinantUnit R : C R) =
    determinantElement R := IsUnit.unit_spec _

noncomputable def localizedDeterminantUnit : (L R)ˣ :=
  Units.map (algebraMap (C R) (L R)) (determinantUnit R)

noncomputable def secondDiagonalUnit : (L R)ˣ :=
  localizedDeterminantUnit R * (upperLeftUnit R)⁻¹

noncomputable def laurentEval (t : (L R)ˣ) :
    LaurentPolynomial R →ₐ[R] L R where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap R (L R)) t
  commutes' r := LaurentPolynomial.eval₂_C (algebraMap R (L R)) t r

noncomputable def secondTorusToL : (splitTorus R 1).Coord →ₐ[R] L R :=
  Algebra.TensorProduct.lift (laurentEval R (secondDiagonalUnit R))
    (Algebra.ofId R (L R)) (fun _ _ => Commute.all _ _)

noncomputable def torusToL : (splitTorus R 2).Coord →ₐ[R] L R :=
  Algebra.TensorProduct.lift (laurentEval R (upperLeftUnit R))
    (secondTorusToL R) (fun _ _ => Commute.all _ _)

noncomputable def localizedEntry (i j : Fin 2) : L R :=
  algebraMap (C R) (L R)
    (GeneralLinearCoordinate.entry (Fin 2) R i j)

noncomputable def lowerCoordinate : L R :=
  localizedEntry R 1 0 * (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)

noncomputable def upperCoordinate : L R :=
  localizedEntry R 0 1 * (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)

noncomputable def lowerEval : Polynomial R →ₐ[R] L R :=
  Polynomial.aeval (lowerCoordinate R)

noncomputable def upperEval : Polynomial R →ₐ[R] L R :=
  Polynomial.aeval (upperCoordinate R)

noncomputable def torusUpperToL :
    ((splitTorus R 2).Coord ⊗[R] Polynomial R) →ₐ[R] L R :=
  Algebra.TensorProduct.lift (torusToL R) (upperEval R)
    (fun _ _ => Commute.all _ _)

noncomputable def inverse : BC R →ₐ[R] L R :=
  Algebra.TensorProduct.lift (lowerEval R) (torusUpperToL R)
    (fun _ _ => Commute.all _ _)

@[simp] theorem laurentEval_T (t : (L R)ˣ) (n : ℤ) :
    laurentEval R t (LaurentPolynomial.T n) = ((t ^ n : (L R)ˣ) : L R) := by
  exact LaurentPolynomial.eval₂_T (algebraMap R (L R)) t n

@[simp] theorem localizedDeterminantUnit_val :
    (localizedDeterminantUnit R : L R) =
      algebraMap (C R) (L R) (determinantElement R) := by
  change algebraMap (C R) (L R) (determinantUnit R : C R) = _
  rw [determinantUnit_val]

@[simp] theorem secondDiagonalUnit_val :
    (secondDiagonalUnit R : L R) =
      algebraMap (C R) (L R) (determinantElement R) *
        (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) := by
  rw [secondDiagonalUnit]
  rfl

@[simp] theorem torusToL_firstWeight :
    torusToL R
        (torusCharacter R 2 GL2SplitReductive.firstWeight) =
      (upperLeftUnit R : L R) := by
  change torusToL R
      ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R]
        ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) = _
  simp [torusToL, secondTorusToL]

@[simp] theorem torusToL_secondWeight :
    torusToL R
        (torusCharacter R 2 GL2SplitReductive.secondWeight) =
      (secondDiagonalUnit R : L R) := by
  change torusToL R
      ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R]
        ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))) = _
  simp [torusToL, secondTorusToL]

@[simp] theorem localizedEntry_zero_zero :
    localizedEntry R 0 0 = (upperLeftUnit R : L R) := by
  rw [localizedEntry, upperLeftUnit_val]
  rfl

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
theorem determinantElement_eq_entries :
    determinantElement R =
      GeneralLinearCoordinate.entry (Fin 2) R 0 0 *
          GeneralLinearCoordinate.entry (Fin 2) R 1 1 -
        GeneralLinearCoordinate.entry (Fin 2) R 0 1 *
          GeneralLinearCoordinate.entry (Fin 2) R 1 0 := by
  simp [determinantElement, GeneralLinearCoordinate.universalDeterminant,
    GeneralLinearCoordinate.universalMatrix, Matrix.det_fin_two,
    GeneralLinearCoordinate.entry, Matrix.mvPolynomialX]

theorem localizedEntries_det :
    localizedEntry R 0 0 * localizedEntry R 1 1 -
        localizedEntry R 0 1 * localizedEntry R 1 0 =
      (localizedDeterminantUnit R : L R) := by
  rw [localizedDeterminantUnit_val]
  change
    algebraMap (C R) (L R)
          (GeneralLinearCoordinate.entry (Fin 2) R 0 0) *
        algebraMap (C R) (L R)
          (GeneralLinearCoordinate.entry (Fin 2) R 1 1) -
      algebraMap (C R) (L R)
          (GeneralLinearCoordinate.entry (Fin 2) R 0 1) *
        algebraMap (C R) (L R)
          (GeneralLinearCoordinate.entry (Fin 2) R 1 0) =
      algebraMap (C R) (L R) (determinantElement R)
  rw [← map_mul, ← map_mul, ← map_sub, determinantElement_eq_entries]

@[simp] theorem lowerEval_X :
    lowerEval R Polynomial.X = lowerCoordinate R := by
  simp [lowerEval]

@[simp] theorem upperEval_X :
    upperEval R Polynomial.X = upperCoordinate R := by
  simp [upperEval]

theorem inverse_tmul (p : Polynomial R) (t : (splitTorus R 2).Coord)
    (q : Polynomial R) :
    inverse R (p ⊗ₜ[R] (t ⊗ₜ[R] q)) =
      lowerEval R p * (torusToL R t * upperEval R q) := by
  rw [inverse, Algebra.TensorProduct.lift_tmul,
    torusUpperToL, Algebra.TensorProduct.lift_tmul]

@[simp] theorem inverse_bigCellPullback_entry_zero_zero :
    inverse R
        (GL2SplitReductive.bigCellPullback (R := R)
          (GeneralLinearCoordinate.entry (Fin 2) R 0 0)) =
      localizedEntry R 0 0 := by
  rw [GL2SplitReductive.bigCellPullback_entry_zero_zero, inverse_tmul]
  simp only [map_one, one_mul, mul_one]
  rw [torusToL_firstWeight, localizedEntry_zero_zero]

@[simp] theorem inverse_bigCellPullback_entry_zero_one :
    inverse R
        (GL2SplitReductive.bigCellPullback (R := R)
          (GeneralLinearCoordinate.entry (Fin 2) R 0 1)) =
      localizedEntry R 0 1 := by
  rw [GL2SplitReductive.bigCellPullback_entry_zero_one, inverse_tmul]
  simp only [map_one, one_mul, upperEval_X, torusToL_firstWeight]
  rw [upperCoordinate]
  calc
    (upperLeftUnit R : L R) *
        (localizedEntry R 0 1 *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)) =
      localizedEntry R 0 1 *
        ((upperLeftUnit R : L R) *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)) := by ring
    _ = localizedEntry R 0 1 := by rw [Units.mul_inv, mul_one]

@[simp] theorem inverse_bigCellPullback_entry_one_zero :
    inverse R
        (GL2SplitReductive.bigCellPullback (R := R)
          (GeneralLinearCoordinate.entry (Fin 2) R 1 0)) =
      localizedEntry R 1 0 := by
  rw [GL2SplitReductive.bigCellPullback_entry_one_zero, inverse_tmul]
  simp only [lowerEval_X, map_one, mul_one, torusToL_firstWeight]
  rw [lowerCoordinate]
  calc
    localizedEntry R 1 0 *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) *
        (upperLeftUnit R : L R) =
      localizedEntry R 1 0 *
        ((((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) *
          (upperLeftUnit R : L R)) := by ring
    _ = localizedEntry R 1 0 := by rw [Units.inv_mul, mul_one]

@[simp] theorem inverse_bigCellPullback_entry_one_one :
    inverse R
        (GL2SplitReductive.bigCellPullback (R := R)
          (GeneralLinearCoordinate.entry (Fin 2) R 1 1)) =
      localizedEntry R 1 1 := by
  rw [GL2SplitReductive.bigCellPullback_entry_one_one, map_add,
    inverse_tmul, inverse_tmul]
  simp only [lowerEval_X, upperEval_X, map_one, one_mul, mul_one,
    torusToL_firstWeight, torusToL_secondWeight]
  rw [lowerCoordinate, upperCoordinate, secondDiagonalUnit_val]
  have hmul :
      (upperLeftUnit R : L R) *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) = 1 :=
    Units.mul_inv (upperLeftUnit R)
  have hinvmul :
      (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) *
          (upperLeftUnit R : L R) = 1 :=
    Units.inv_mul (upperLeftUnit R)
  have hdet := localizedEntries_det R
  rw [localizedDeterminantUnit_val] at hdet
  calc
    (localizedEntry R 1 0 *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)) *
        ((upperLeftUnit R : L R) *
          (localizedEntry R 0 1 *
            (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R))) +
      algebraMap (C R) (L R) (determinantElement R) *
        (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) =
      localizedEntry R 1 0 * localizedEntry R 0 1 *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) +
        algebraMap (C R) (L R) (determinantElement R) *
          (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) := by
            rw [show
              (localizedEntry R 1 0 *
                  (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)) *
                ((upperLeftUnit R : L R) *
                  (localizedEntry R 0 1 *
                    (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R))) =
                localizedEntry R 1 0 *
                  ((((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) *
                    (upperLeftUnit R : L R)) *
                  localizedEntry R 0 1 *
                  (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) by ring,
              hinvmul]
            ring
    _ = (localizedEntry R 0 1 * localizedEntry R 1 0 +
          algebraMap (C R) (L R) (determinantElement R)) *
        (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) := by ring
    _ = (localizedEntry R 0 0 * localizedEntry R 1 1) *
        (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) := by
          congr 1
          linear_combination -hdet
    _ = localizedEntry R 1 1 := by
      rw [localizedEntry_zero_zero]
      calc
        (upperLeftUnit R : L R) * localizedEntry R 1 1 *
            (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R) =
          localizedEntry R 1 1 *
            ((upperLeftUnit R : L R) *
              (((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)) := by ring
        _ = localizedEntry R 1 1 := by rw [hmul, mul_one]

theorem inverse_comp_bigCellPullback :
    (inverse R).comp (GL2SplitReductive.bigCellPullback (R := R)) =
      IsScalarTower.toAlgHom R (C R) (L R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j
  · exact inverse_bigCellPullback_entry_zero_zero R
  · exact inverse_bigCellPullback_entry_zero_one R
  · exact inverse_bigCellPullback_entry_one_zero R
  · exact inverse_bigCellPullback_entry_one_one R

theorem inverse_comp_forward :
    (inverse R).comp (forward R) = AlgHom.id R (L R) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (upperLeft R))
  apply AlgHom.ext
  intro x
  change inverse R (forward R (algebraMap (C R) (L R) x)) =
    algebraMap (C R) (L R) x
  rw [forward_algebraMap]
  exact congrArg (fun f : C R →ₐ[R] L R => f x)
    (inverse_comp_bigCellPullback R)

/-! The three canonical factor inclusions into the coordinate ring of
`U⁻ × T² × U⁺`. -/

noncomputable def lowerToBC : Polynomial R →ₐ[R] BC R :=
  Algebra.TensorProduct.includeLeft

noncomputable def torusToBC : (splitTorus R 2).Coord →ₐ[R] BC R :=
  firstTorusToBC R

noncomputable def upperToBC : Polynomial R →ₐ[R] BC R :=
  (Algebra.TensorProduct.includeRight :
    ((splitTorus R 2).Coord ⊗[R] Polynomial R) →ₐ[R] BC R).comp
      (Algebra.TensorProduct.includeRight :
        Polynomial R →ₐ[R]
          ((splitTorus R 2).Coord ⊗[R] Polynomial R))

noncomputable def torusUpperToBC :
    ((splitTorus R 2).Coord ⊗[R] Polynomial R) →ₐ[R] BC R :=
  Algebra.TensorProduct.includeRight

@[simp] theorem lowerToBC_apply (p : Polynomial R) :
    lowerToBC R p = p ⊗ₜ[R]
      (1 : (splitTorus R 2).Coord ⊗[R] Polynomial R) := rfl

@[simp] theorem torusToBC_apply (t : (splitTorus R 2).Coord) :
    torusToBC R t =
      (1 : Polynomial R) ⊗ₜ[R] (t ⊗ₜ[R] (1 : Polynomial R)) := rfl

@[simp] theorem upperToBC_apply (q : Polynomial R) :
    upperToBC R q =
      (1 : Polynomial R) ⊗ₜ[R]
        ((1 : (splitTorus R 2).Coord) ⊗ₜ[R] q) := rfl

noncomputable def firstLaurentToTorus :
    LaurentPolynomial R →ₐ[R] (splitTorus R 2).Coord :=
  Algebra.TensorProduct.includeLeft

noncomputable def secondTorusToTorus :
    (splitTorus R 1).Coord →ₐ[R] (splitTorus R 2).Coord :=
  Algebra.TensorProduct.includeRight

noncomputable def secondLaurentToTorusOne :
    LaurentPolynomial R →ₐ[R] (splitTorus R 1).Coord :=
  Algebra.TensorProduct.includeLeft

noncomputable def secondLaurentToTorus :
    LaurentPolynomial R →ₐ[R] (splitTorus R 2).Coord :=
  (secondTorusToTorus R).comp (secondLaurentToTorusOne R)

noncomputable def firstLaurentToBC : LaurentPolynomial R →ₐ[R] BC R :=
  (torusToBC R).comp (firstLaurentToTorus R)

noncomputable def secondTorusToBC :
    (splitTorus R 1).Coord →ₐ[R] BC R :=
  (torusToBC R).comp (secondTorusToTorus R)

noncomputable def secondLaurentToBC : LaurentPolynomial R →ₐ[R] BC R :=
  (torusToBC R).comp (secondLaurentToTorus R)

noncomputable def firstCharacterUnit : ((splitTorus R 2).Coord)ˣ :=
  Units.map (firstLaurentToTorus R).toRingHom
    (LaurentPowerMap.tUnit R)

noncomputable def secondCharacterUnit : ((splitTorus R 2).Coord)ˣ :=
  Units.map (secondLaurentToTorus R).toRingHom
    (LaurentPowerMap.tUnit R)

@[simp] theorem firstCharacterUnit_val :
    (firstCharacterUnit R : (splitTorus R 2).Coord) =
      torusCharacter R 2 GL2SplitReductive.firstWeight :=
  by
    change (LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R]
        (1 : (splitTorus R 1).Coord) = _
    change (LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R]
        (1 : (splitTorus R 1).Coord) =
      (LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R]
        ((LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))
    rw [LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]

@[simp] theorem secondCharacterUnit_val :
    (secondCharacterUnit R : (splitTorus R 2).Coord) =
      torusCharacter R 2 GL2SplitReductive.secondWeight :=
  by
    change (1 : LaurentPolynomial R) ⊗ₜ[R]
        ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)) = _
    change (1 : LaurentPolynomial R) ⊗ₜ[R]
        ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R)) =
      (LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R]
        ((LaurentPolynomial.T 1 : LaurentPolynomial R) ⊗ₜ[R] (1 : R))
    rw [LaurentPolynomial.T_zero]

theorem firstCharacterUnit_zpow_val (n : ℤ) :
    (((firstCharacterUnit R) ^ n : ((splitTorus R 2).Coord)ˣ) :
        (splitTorus R 2).Coord) =
      firstLaurentToTorus R (LaurentPolynomial.T n) := by
  have hunit :
      (firstCharacterUnit R) ^ n =
        Units.map (firstLaurentToTorus R).toRingHom
          ((LaurentPowerMap.tUnit R) ^ n) := by
    rw [firstCharacterUnit, map_zpow]
  rw [hunit]
  change firstLaurentToTorus R
      ((((LaurentPowerMap.tUnit R) ^ n : (LaurentPolynomial R)ˣ) :
        LaurentPolynomial R)) = _
  rw [LaurentPowerMap.tUnit_zpow_val]

theorem secondCharacterUnit_zpow_val (n : ℤ) :
    (((secondCharacterUnit R) ^ n : ((splitTorus R 2).Coord)ˣ) :
        (splitTorus R 2).Coord) =
      secondLaurentToTorus R (LaurentPolynomial.T n) := by
  have hunit :
      (secondCharacterUnit R) ^ n =
        Units.map (secondLaurentToTorus R).toRingHom
          ((LaurentPowerMap.tUnit R) ^ n) := by
    rw [secondCharacterUnit, map_zpow]
  rw [hunit]
  change secondLaurentToTorus R
      ((((LaurentPowerMap.tUnit R) ^ n : (LaurentPolynomial R)ˣ) :
        LaurentPolynomial R)) = _
  rw [LaurentPowerMap.tUnit_zpow_val]

noncomputable def firstBCUnit : (BC R)ˣ :=
  Units.map (torusToBC R).toRingHom (firstCharacterUnit R)

noncomputable def secondBCUnit : (BC R)ˣ :=
  Units.map (torusToBC R).toRingHom (secondCharacterUnit R)

@[simp] theorem firstBCUnit_val :
    (firstBCUnit R : BC R) =
      torusToBC R (torusCharacter R 2 GL2SplitReductive.firstWeight) := by
  change torusToBC R (firstCharacterUnit R : (splitTorus R 2).Coord) = _
  rw [firstCharacterUnit_val]

@[simp] theorem secondBCUnit_val :
    (secondBCUnit R : BC R) =
      torusToBC R (torusCharacter R 2 GL2SplitReductive.secondWeight) := by
  change torusToBC R (secondCharacterUnit R : (splitTorus R 2).Coord) = _
  rw [secondCharacterUnit_val]

theorem firstBCUnit_zpow_val (n : ℤ) :
    (((firstBCUnit R) ^ n : (BC R)ˣ) : BC R) =
      firstLaurentToBC R (LaurentPolynomial.T n) := by
  have hunit :
      (firstBCUnit R) ^ n =
        Units.map (torusToBC R).toRingHom ((firstCharacterUnit R) ^ n) := by
    rw [firstBCUnit, map_zpow]
  rw [hunit]
  change torusToBC R
      ((((firstCharacterUnit R) ^ n : ((splitTorus R 2).Coord)ˣ) :
        (splitTorus R 2).Coord)) = _
  rw [firstCharacterUnit_zpow_val]
  rfl

theorem secondBCUnit_zpow_val (n : ℤ) :
    (((secondBCUnit R) ^ n : (BC R)ˣ) : BC R) =
      secondLaurentToBC R (LaurentPolynomial.T n) := by
  have hunit :
      (secondBCUnit R) ^ n =
        Units.map (torusToBC R).toRingHom ((secondCharacterUnit R) ^ n) := by
    rw [secondBCUnit, map_zpow]
  rw [hunit]
  change torusToBC R
      ((((secondCharacterUnit R) ^ n : ((splitTorus R 2).Coord)ˣ) :
        (splitTorus R 2).Coord)) = _
  rw [secondCharacterUnit_zpow_val]
  rfl

theorem bigCellPullback_entry_zero_zero_factor :
    GL2SplitReductive.bigCellPullback (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R 0 0) =
      (firstBCUnit R : BC R) := by
  rw [GL2SplitReductive.bigCellPullback_entry_zero_zero,
    firstBCUnit_val, torusToBC_apply]

theorem bigCellPullback_entry_zero_one_factor :
    GL2SplitReductive.bigCellPullback (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R 0 1) =
      (firstBCUnit R : BC R) * upperToBC R Polynomial.X := by
  rw [GL2SplitReductive.bigCellPullback_entry_zero_one,
    firstBCUnit_val, torusToBC_apply, upperToBC_apply,
    Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp
  all_goals first | (erw [mul_one]; done) | (erw [one_mul]; done) | skip

theorem bigCellPullback_entry_one_zero_factor :
    GL2SplitReductive.bigCellPullback (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R 1 0) =
      lowerToBC R Polynomial.X * (firstBCUnit R : BC R) := by
  rw [GL2SplitReductive.bigCellPullback_entry_one_zero,
    lowerToBC_apply, firstBCUnit_val, torusToBC_apply,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp
  all_goals first | (erw [mul_one]; done) | (erw [one_mul]; done) | skip

theorem bigCellPullback_entry_one_one_factor :
    GL2SplitReductive.bigCellPullback (R := R)
        (GeneralLinearCoordinate.entry (Fin 2) R 1 1) =
      lowerToBC R Polynomial.X * (firstBCUnit R : BC R) *
          upperToBC R Polynomial.X +
        (secondBCUnit R : BC R) := by
  rw [GL2SplitReductive.bigCellPullback_entry_one_one,
    lowerToBC_apply, firstBCUnit_val, secondBCUnit_val,
    upperToBC_apply]
  change
    Polynomial.X ⊗ₜ[R]
          (torusCharacter R 2 GL2SplitReductive.firstWeight ⊗ₜ[R]
            Polynomial.X) +
        (1 : Polynomial R) ⊗ₜ[R]
          (torusCharacter R 2 GL2SplitReductive.secondWeight ⊗ₜ[R]
            (1 : Polynomial R)) =
      ((Polynomial.X ⊗ₜ[R]
          (1 : (splitTorus R 2).Coord ⊗[R] Polynomial R)) *
        ((1 : Polynomial R) ⊗ₜ[R]
          (torusCharacter R 2 GL2SplitReductive.firstWeight ⊗ₜ[R]
            (1 : Polynomial R)))) *
        ((1 : Polynomial R) ⊗ₜ[R]
          ((1 : (splitTorus R 2).Coord) ⊗ₜ[R] Polynomial.X)) +
      (1 : Polynomial R) ⊗ₜ[R]
        (torusCharacter R 2 GL2SplitReductive.secondWeight ⊗ₜ[R]
          (1 : Polynomial R))
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem bigCellPullback_determinantElement :
    GL2SplitReductive.bigCellPullback (R := R) (determinantElement R) =
      (firstBCUnit R : BC R) * (secondBCUnit R : BC R) := by
  rw [determinantElement_eq_entries, map_sub, map_mul, map_mul,
    bigCellPullback_entry_zero_zero_factor,
    bigCellPullback_entry_zero_one_factor,
    bigCellPullback_entry_one_zero_factor,
    bigCellPullback_entry_one_one_factor]
  ring

theorem forward_upperLeftUnit :
    Units.map (forward R).toRingHom (upperLeftUnit R) = firstBCUnit R := by
  apply Units.ext
  change forward R (upperLeftUnit R : L R) = (firstBCUnit R : BC R)
  rw [upperLeftUnit_val, forward_algebraMap, upperLeft,
    bigCellPullback_entry_zero_zero_factor]

theorem forward_upperLeftUnit_inv :
    forward R ((((upperLeftUnit R)⁻¹ : (L R)ˣ) : L R)) =
      (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R) := by
  change ((Units.map (forward R).toRingHom ((upperLeftUnit R)⁻¹) :
    (BC R)ˣ) : BC R) = _
  rw [map_inv, forward_upperLeftUnit]

theorem forward_localizedDeterminantUnit :
    Units.map (forward R).toRingHom (localizedDeterminantUnit R) =
      firstBCUnit R * secondBCUnit R := by
  apply Units.ext
  change forward R (localizedDeterminantUnit R : L R) =
    ((firstBCUnit R * secondBCUnit R : (BC R)ˣ) : BC R)
  rw [localizedDeterminantUnit_val, forward_algebraMap,
    bigCellPullback_determinantElement]
  rfl

theorem forward_secondDiagonalUnit :
    Units.map (forward R).toRingHom (secondDiagonalUnit R) =
      secondBCUnit R := by
  rw [secondDiagonalUnit, map_mul, map_inv, forward_localizedDeterminantUnit,
    forward_upperLeftUnit]
  apply Units.ext
  change
    ((firstBCUnit R : BC R) * (secondBCUnit R : BC R)) *
        (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R) =
      (secondBCUnit R : BC R)
  calc
    ((firstBCUnit R : BC R) * (secondBCUnit R : BC R)) *
        (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R) =
      (secondBCUnit R : BC R) *
        ((firstBCUnit R : BC R) *
          (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R)) := by ring
    _ = (secondBCUnit R : BC R) := by rw [Units.mul_inv, mul_one]

theorem forward_secondDiagonalUnit_val :
    forward R (secondDiagonalUnit R : L R) =
      (secondBCUnit R : BC R) := by
  exact congrArg Units.val (forward_secondDiagonalUnit R)

theorem forward_lowerCoordinate :
    forward R (lowerCoordinate R) = lowerToBC R Polynomial.X := by
  rw [lowerCoordinate, map_mul, localizedEntry, forward_algebraMap,
    bigCellPullback_entry_one_zero_factor, forward_upperLeftUnit_inv]
  calc
    (lowerToBC R Polynomial.X * (firstBCUnit R : BC R)) *
        (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R) =
      lowerToBC R Polynomial.X *
        ((firstBCUnit R : BC R) *
          (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R)) := by ring
    _ = lowerToBC R Polynomial.X := by rw [Units.mul_inv, mul_one]

theorem forward_upperCoordinate :
    forward R (upperCoordinate R) = upperToBC R Polynomial.X := by
  rw [upperCoordinate, map_mul, localizedEntry, forward_algebraMap,
    bigCellPullback_entry_zero_one_factor, forward_upperLeftUnit_inv]
  calc
    ((firstBCUnit R : BC R) * upperToBC R Polynomial.X) *
        (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R) =
      upperToBC R Polynomial.X *
        ((firstBCUnit R : BC R) *
          (((firstBCUnit R)⁻¹ : (BC R)ˣ) : BC R)) := by ring
    _ = upperToBC R Polynomial.X := by rw [Units.mul_inv, mul_one]

theorem forward_comp_lowerEval :
    (forward R).comp (lowerEval R) = lowerToBC R := by
  apply Polynomial.algHom_ext
  change forward R (lowerEval R Polynomial.X) = lowerToBC R Polynomial.X
  rw [lowerEval_X, forward_lowerCoordinate]

theorem forward_comp_upperEval :
    (forward R).comp (upperEval R) = upperToBC R := by
  apply Polynomial.algHom_ext
  change forward R (upperEval R Polynomial.X) = upperToBC R Polynomial.X
  rw [upperEval_X, forward_upperCoordinate]

theorem forward_laurentEval_upperLeft_T (n : ℤ) :
    forward R
        (laurentEval R (upperLeftUnit R) (LaurentPolynomial.T n)) =
      firstLaurentToBC R (LaurentPolynomial.T n) := by
  rw [laurentEval_T]
  change ((Units.map (forward R).toRingHom ((upperLeftUnit R) ^ n) :
    (BC R)ˣ) : BC R) = _
  rw [map_zpow, forward_upperLeftUnit]
  exact firstBCUnit_zpow_val R n

theorem forward_comp_laurentEval_upperLeft :
    (forward R).comp (laurentEval R (upperLeftUnit R)) =
      firstLaurentToBC R := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  change forward R
      (laurentEval R (upperLeftUnit R) (LaurentPolynomial.T n)) =
    firstLaurentToBC R (LaurentPolynomial.T n)
  exact forward_laurentEval_upperLeft_T R n

theorem forward_laurentEval_secondDiagonal_T (n : ℤ) :
    forward R
        (laurentEval R (secondDiagonalUnit R) (LaurentPolynomial.T n)) =
      secondLaurentToBC R (LaurentPolynomial.T n) := by
  rw [laurentEval_T]
  change ((Units.map (forward R).toRingHom ((secondDiagonalUnit R) ^ n) :
    (BC R)ˣ) : BC R) = _
  rw [map_zpow, forward_secondDiagonalUnit]
  exact secondBCUnit_zpow_val R n

theorem forward_comp_laurentEval_secondDiagonal :
    (forward R).comp (laurentEval R (secondDiagonalUnit R)) =
      secondLaurentToBC R := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  change forward R
      (laurentEval R (secondDiagonalUnit R) (LaurentPolynomial.T n)) =
    secondLaurentToBC R (LaurentPolynomial.T n)
  exact forward_laurentEval_secondDiagonal_T R n

theorem forward_comp_secondTorusToL :
    (forward R).comp (secondTorusToL R) = secondTorusToBC R := by
  apply Algebra.TensorProduct.ext'
  intro a r
  change forward R (secondTorusToL R (a ⊗ₜ[R] r)) =
    secondTorusToBC R (a ⊗ₜ[R] r)
  have hlift :
      secondTorusToL R (a ⊗ₜ[R] r) =
        laurentEval R (secondDiagonalUnit R) a * algebraMap R (L R) r := by
    rfl
  rw [hlift, map_mul]
  change forward R (laurentEval R (secondDiagonalUnit R) a) *
      forward R (algebraMap R (L R) r) = _
  rw [(forward R).commutes]
  have ha :
      forward R (laurentEval R (secondDiagonalUnit R) a) =
        secondLaurentToBC R a := by
    simpa only [AlgHom.comp_apply] using! DFunLike.congr_fun
      (forward_comp_laurentEval_secondDiagonal R) a
  rw [ha]
  have htmul :
      a ⊗ₜ[R] r =
        secondLaurentToTorusOne R a *
          algebraMap R (splitTorus R 1).Coord r := by
    change a ⊗ₜ[R] r =
      (Algebra.TensorProduct.includeLeft :
        (AffineGroupHopf.multiplicativeGroup R).Coord →ₐ[R]
          ((AffineGroupHopf.multiplicativeGroup R).Coord ⊗[R]
            (AffineGroupHopf.pow
              (AffineGroupHopf.multiplicativeGroup R) 0).Coord)) a *
        algebraMap R
          ((AffineGroupHopf.multiplicativeGroup R).Coord ⊗[R]
            (AffineGroupHopf.pow
              (AffineGroupHopf.multiplicativeGroup R) 0).Coord) r
    have hid := DFunLike.congr_fun
      (Algebra.TensorProduct.lift_includeLeft_includeRight
        (R := R) (S := R)
        (A := (AffineGroupHopf.multiplicativeGroup R).Coord)
        (B := (AffineGroupHopf.pow
          (AffineGroupHopf.multiplicativeGroup R) 0).Coord))
      (a ⊗ₜ[R] r)
    rw [← (Algebra.TensorProduct.includeRight :
      (AffineGroupHopf.pow
          (AffineGroupHopf.multiplicativeGroup R) 0).Coord →ₐ[R]
        ((AffineGroupHopf.multiplicativeGroup R).Coord ⊗[R]
          (AffineGroupHopf.pow
            (AffineGroupHopf.multiplicativeGroup R) 0).Coord)).commutes r]
    symm
    simpa only [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] using! hid
  calc
    secondLaurentToBC R a * algebraMap R (BC R) r =
        secondTorusToBC R (secondLaurentToTorusOne R a) *
          secondTorusToBC R
            (algebraMap R (splitTorus R 1).Coord r) := by
      rw [(secondTorusToBC R).commutes]
      rfl
    _ = secondTorusToBC R
        (secondLaurentToTorusOne R a *
          algebraMap R (splitTorus R 1).Coord r) := by rw [map_mul]
    _ = secondTorusToBC R (a ⊗ₜ[R] r) := by rw [← htmul]

theorem forward_comp_torusToL :
    (forward R).comp (torusToL R) = torusToBC R := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change forward R (torusToL R (a ⊗ₜ[R] b)) =
    torusToBC R (a ⊗ₜ[R] b)
  have hlift :
      torusToL R (a ⊗ₜ[R] b) =
        laurentEval R (upperLeftUnit R) a * secondTorusToL R b := by
    rfl
  rw [hlift, map_mul]
  have ha :
      forward R (laurentEval R (upperLeftUnit R) a) =
        firstLaurentToBC R a := by
    simpa only [AlgHom.comp_apply] using! DFunLike.congr_fun
      (forward_comp_laurentEval_upperLeft R) a
  have hb : forward R (secondTorusToL R b) = secondTorusToBC R b := by
    simpa only [AlgHom.comp_apply] using!
      DFunLike.congr_fun (forward_comp_secondTorusToL R) b
  rw [ha, hb]
  have htmul :
      a ⊗ₜ[R] b =
        firstLaurentToTorus R a * secondTorusToTorus R b := by
    have hid := DFunLike.congr_fun
      (Algebra.TensorProduct.lift_includeLeft_includeRight
        (R := R) (S := R)
        (A := (AffineGroupHopf.multiplicativeGroup R).Coord)
        (B := (splitTorus R 1).Coord))
      (a ⊗ₜ[R] b)
    have hprod :
        firstLaurentToTorus R a * secondTorusToTorus R b =
          a ⊗ₜ[R] b := by
      simpa only [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] using! hid
    exact hprod.symm
  calc
    firstLaurentToBC R a * secondTorusToBC R b =
        torusToBC R (firstLaurentToTorus R a) *
          torusToBC R (secondTorusToTorus R b) := by rfl
    _ = torusToBC R
        (firstLaurentToTorus R a * secondTorusToTorus R b) := by rw [map_mul]
    _ = torusToBC R (a ⊗ₜ[R] b) := by rw [← htmul]

theorem forward_comp_torusUpperToL :
    (forward R).comp (torusUpperToL R) = torusUpperToBC R := by
  apply Algebra.TensorProduct.ext'
  intro t q
  change forward R (torusUpperToL R (t ⊗ₜ[R] q)) =
    torusUpperToBC R (t ⊗ₜ[R] q)
  have hlift :
      torusUpperToL R (t ⊗ₜ[R] q) =
        torusToL R t * upperEval R q := by
    rw [torusUpperToL, Algebra.TensorProduct.lift_tmul]
  rw [hlift, map_mul]
  have ht : forward R (torusToL R t) = torusToBC R t := by
    simpa only [AlgHom.comp_apply] using!
      DFunLike.congr_fun (forward_comp_torusToL R) t
  have hq : forward R (upperEval R q) = upperToBC R q := by
    simpa only [AlgHom.comp_apply] using!
      DFunLike.congr_fun (forward_comp_upperEval R) q
  rw [ht, hq]
  have htmul :
      t ⊗ₜ[R] q =
        (Algebra.TensorProduct.includeLeft :
          (splitTorus R 2).Coord →ₐ[R]
            ((splitTorus R 2).Coord ⊗[R] Polynomial R)) t *
        (Algebra.TensorProduct.includeRight :
          Polynomial R →ₐ[R]
            ((splitTorus R 2).Coord ⊗[R] Polynomial R)) q := by
    change t ⊗ₜ[R] q =
      (t ⊗ₜ[R] (1 : Polynomial R)) *
        ((1 : (splitTorus R 2).Coord) ⊗ₜ[R] q)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  calc
    torusToBC R t * upperToBC R q =
        torusUpperToBC R
            ((Algebra.TensorProduct.includeLeft :
              (splitTorus R 2).Coord →ₐ[R]
                ((splitTorus R 2).Coord ⊗[R] Polynomial R)) t) *
          torusUpperToBC R
            ((Algebra.TensorProduct.includeRight :
              Polynomial R →ₐ[R]
                ((splitTorus R 2).Coord ⊗[R] Polynomial R)) q) := by rfl
    _ = torusUpperToBC R
        ((Algebra.TensorProduct.includeLeft :
            (splitTorus R 2).Coord →ₐ[R]
              ((splitTorus R 2).Coord ⊗[R] Polynomial R)) t *
          (Algebra.TensorProduct.includeRight :
            Polynomial R →ₐ[R]
              ((splitTorus R 2).Coord ⊗[R] Polynomial R)) q) := by rw [map_mul]
    _ = torusUpperToBC R (t ⊗ₜ[R] q) := by rw [← htmul]

theorem forward_comp_inverse :
    (forward R).comp (inverse R) = AlgHom.id R (BC R) := by
  apply Algebra.TensorProduct.ext'
  intro p tq
  rw [AlgHom.comp_apply, inverse, Algebra.TensorProduct.lift_tmul, map_mul]
  have hp : forward R (lowerEval R p) = lowerToBC R p := by
    simpa only [AlgHom.comp_apply] using!
      DFunLike.congr_fun (forward_comp_lowerEval R) p
  have htq : forward R (torusUpperToL R tq) = torusUpperToBC R tq := by
    simpa only [AlgHom.comp_apply] using!
      DFunLike.congr_fun (forward_comp_torusUpperToL R) tq
  rw [hp, htq]
  change
    (Algebra.TensorProduct.includeLeft : Polynomial R →ₐ[R] BC R) p *
        (Algebra.TensorProduct.includeRight :
          ((splitTorus R 2).Coord ⊗[R] Polynomial R) →ₐ[R] BC R) tq =
      p ⊗ₜ[R] tq
  change
    (p ⊗ₜ[R]
        (1 : (splitTorus R 2).Coord ⊗[R] Polynomial R)) *
      ((1 : Polynomial R) ⊗ₜ[R] tq) = p ⊗ₜ[R] tq
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

noncomputable def bigCellAlgEquiv : L R ≃ₐ[R] BC R :=
  AlgEquiv.ofAlgHom (forward R) (inverse R)
    (forward_comp_inverse R) (inverse_comp_forward R)

@[simp] theorem bigCellAlgEquiv_algebraMap (x : C R) :
    bigCellAlgEquiv R (algebraMap (C R) (L R) x) =
      GL2SplitReductive.bigCellPullback (R := R) x := by
  exact forward_algebraMap R x

end StandardModularIntegralGL2BigCell
end VasiuICM
