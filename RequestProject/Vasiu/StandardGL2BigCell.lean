import RequestProject.Vasiu.StandardGL2RankOne

/-!
# The principal big cell in represented `SL₂`

This module proves the coordinate-algebra form of the rank-one big-cell
decomposition.  It constructs mutually inverse maps

```text
O(SL₂)[a⁻¹] ⇄ K[l, t, t⁻¹, u]
```

where `a` is the upper-left matrix coordinate.  The forward map is induced by
the actual represented product `U⁻ T U⁺`; the inverse recovers
`l = c/a`, `t = a`, and `u = b/a`.  The determinant-one equation of the actual
universal represented `SL₂` point supplies the bottom-right identity.

This is a principal-localization theorem.  Schematic density of this
principal open and the final SGA 3 reductivity criterion remain separate
mathematical steps.
-/

namespace VasiuICM
namespace StandardGL2RankOne
namespace BigCellCoordinate

variable (K : Type) [Field K]

abbrev S := (specialLinear K).toAffineGroup.Coord

noncomputable def upperLeft : S K :=
  (specialLinear K).inclusion (GeneralLinearCoordinate.entry (Fin 2) K 0 0)

/- The principal coordinate is genuinely nonzero in the actual represented
  determinant kernel: its value at the identity point is one.  This is only
  a necessary input for the later determinant-hypersurface domain argument;
  it is not a non-zero-divisor or density statement. -/
theorem upperLeft_ne_zero : upperLeft K ≠ 0 := by
  intro h
  have hc := congrArg (fun x =>
      (Bialgebra.counitAlgHom K ((specialLinear K).toAffineGroup.Coord)) x) h
  dsimp [upperLeft] at hc
  rw [map_zero] at hc
  change (GeneralLinearCoordinate.counitAlgHom (Fin 2) K)
      (GeneralLinearCoordinate.entry (Fin 2) K 0 0) = 0 at hc
  rw [GeneralLinearCoordinate.counitAlgHom_entry] at hc
  exact one_ne_zero hc

/- The same identity-point evaluation rules out nilpotence.  This remains
  weaker than the non-zero-divisor statement needed for localization
  injectivity and schematic density. -/
theorem upperLeft_not_nilpotent : ¬ IsNilpotent (upperLeft K) := by
  intro hnil
  obtain ⟨n, hn⟩ := hnil
  let e : (specialLinear K).toAffineGroup.Points K := 1
  have he : e.toAlgHom (upperLeft K) = 1 := by
    dsimp [e, upperLeft]
    change (1 : (specialLinear K).toAffineGroup.Points K)
        ((specialLinear K).ideal.mkAlgHom
          (GeneralLinearCoordinate.entry (Fin 2) K 0 0)) = 1
    rw [AffineGroupHopf.Points.one_apply]
    simp [HopfIdeal.counit_mk, GeneralLinearCoordinate.counitAlgHom_entry]
    change (GeneralLinearCoordinate.counitAlgHom (Fin 2) K)
        (GeneralLinearCoordinate.entry (Fin 2) K 0 0) = 1
    rw [GeneralLinearCoordinate.counitAlgHom_entry]
    simp
  have hc := congrArg (fun x => (AffineGroupHopf.Points.toAlgHom e) x) hn
  change e.toAlgHom (upperLeft K ^ n) = e.toAlgHom 0 at hc
  rw [map_pow, he, map_zero] at hc
  simpa using! hc

/- The actual represented determinant-one coordinate algebra is the prime
   determinant hypersurface proved in `StandardGL2RankOne`. -/
theorem coord_isDomain : IsDomain (S K) :=
  StandardGL2RankOne.specialLinearCoord_isDomain K

/- Hence the principal coordinate is a non-zero-divisor, not merely a
   nonzero or nonnilpotent function. -/
theorem upperLeft_mem_nonZeroDivisors :
    upperLeft K ∈ nonZeroDivisors (S K) := by
  letI : IsDomain (S K) := coord_isDomain K
  exact mem_nonZeroDivisors_of_ne_zero (upperLeft_ne_zero K)

abbrev L := Localization.Away (upperLeft K)

/- Algebraically, this is schematic density of the principal open: functions
   on represented `SL₂` are determined after restriction to `D(upperLeft)`. -/
theorem localization_algebraMap_injective :
    Function.Injective (algebraMap (S K) (L K)) := by
  letI : IsDomain (S K) := coord_isDomain K
  exact IsLocalization.injective (L K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (upperLeft_ne_zero K))

abbrev BC := MvPolynomial (Fin 2) (LaurentPolynomial K)

noncomputable def torusUnit : (BC K)ˣ :=
  Units.map (algebraMap (LaurentPolynomial K) (BC K))
    (LaurentPowerMap.tUnit K)

@[simp] theorem torusUnit_val : (torusUnit K : BC K) =
    algebraMap (LaurentPolynomial K) (BC K) (LaurentPolynomial.T 1) := rfl

noncomputable def cellPoint : (specialLinear K).toAffineGroup.Points (BC K) :=
  lowerSpecialLinearPoint K (MvPolynomial.X 0) *
    corootSpecialLinearPoint K (torusUnit K) *
    upperSpecialLinearPoint K (MvPolynomial.X 1)

theorem cellPoint_matrix :
    specialLinearMatrix K (cellPoint K) =
      lowerPointMatrix (MvPolynomial.X 0 : BC K) *
        corootPointMatrix (torusUnit K) *
        upperPointMatrix (MvPolynomial.X 1 : BC K) := by
  change GeneralLinearCoordinate.affineGroupPointsEquiv (Fin 2) K
      (AffineGroupHopf.Hom.pointsMap (A := BC K) (specialLinear K).inclusion
        (cellPoint K)) = _
  have hinc :
      AffineGroupHopf.Hom.pointsMap (A := BC K) (specialLinear K).inclusion
          (cellPoint K) =
        AffineGroupHopf.Hom.pointsMap (A := BC K) (specialLinear K).inclusion
            (lowerSpecialLinearPoint K (MvPolynomial.X 0)) *
          AffineGroupHopf.Hom.pointsMap (A := BC K) (specialLinear K).inclusion
            (corootSpecialLinearPoint K (torusUnit K)) *
          AffineGroupHopf.Hom.pointsMap (A := BC K) (specialLinear K).inclusion
            (upperSpecialLinearPoint K (MvPolynomial.X 1)) := by
    simp only [cellPoint, map_mul]
  rw [hinc,
    inclusion_lowerSpecialLinearPoint, inclusion_corootSpecialLinearPoint,
    inclusion_upperSpecialLinearPoint,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    GeneralLinearCoordinate.affineGroupPointsEquiv_map_mul,
    lowerImagePoint_matrix, corootImagePoint_matrix, upperImagePoint_matrix]

theorem cellPoint_entry (i j : Fin 2) :
    (cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K i j)) =
      (lowerPointMatrix (MvPolynomial.X 0 : BC K) *
        corootPointMatrix (torusUnit K) *
        upperPointMatrix (MvPolynomial.X 1 : BC K)) i j := by
  change specialLinearMatrix K (cellPoint K) i j = _
  rw [cellPoint_matrix]

theorem cellPoint_upperLeft :
    (cellPoint K : S K →ₐ[K] BC K) (upperLeft K) =
      algebraMap (LaurentPolynomial K) (BC K) (LaurentPolynomial.T 1) := by
  rw [upperLeft, cellPoint_entry]
  simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem cellPoint_upperLeft_isUnit :
    IsUnit ((cellPoint K : S K →ₐ[K] BC K) (upperLeft K)) := by
  rw [cellPoint_upperLeft]
  exact IsUnit.map (algebraMap (LaurentPolynomial K) (BC K))
    (LaurentPowerMap.tUnit K).isUnit

noncomputable def forward : L K →ₐ[K] BC K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (upperLeft K))
    (f := (cellPoint K : S K →ₐ[K] BC K)) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (cellPoint_upperLeft_isUnit K).pow n)

@[simp] theorem forward_algebraMap (x : S K) :
    forward K (algebraMap (S K) (L K) x) = (cellPoint K : S K →ₐ[K] BC K) x := by
  exact IsLocalization.lift_eq _ x

noncomputable def upperLeftUnit : (L K)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (upperLeft K)).unit

@[simp] theorem upperLeftUnit_val : (upperLeftUnit K : L K) =
    algebraMap (S K) (L K) (upperLeft K) :=
  IsUnit.unit_spec _

noncomputable def torusToL : LaurentPolynomial K →ₐ[K] L K where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap K (L K)) (upperLeftUnit K)
  commutes' r := LaurentPolynomial.eval₂_C (algebraMap K (L K)) (upperLeftUnit K) r

@[simp] theorem torusToL_T (n : ℤ) :
    torusToL K (LaurentPolynomial.T n) = ((upperLeftUnit K ^ n : (L K)ˣ) : L K) := by
  exact LaurentPolynomial.eval₂_T (algebraMap K (L K)) (upperLeftUnit K) n

noncomputable def localizedEntry (i j : Fin 2) : L K :=
  algebraMap (S K) (L K)
    ((specialLinear K).inclusion (GeneralLinearCoordinate.entry (Fin 2) K i j))

theorem localizedEntry_zero_zero : localizedEntry K 0 0 = (upperLeftUnit K : L K) := by
  rw [localizedEntry, upperLeftUnit_val]
  rfl

noncomputable def lowerCoordinate : L K :=
  localizedEntry K 1 0 * (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)

noncomputable def upperCoordinate : L K :=
  localizedEntry K 0 1 * (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)

noncomputable def inverse : BC K →ₐ[K] L K where
  toRingHom := MvPolynomial.eval₂Hom (torusToL K).toRingHom
    (fun i => if i = 0 then lowerCoordinate K else upperCoordinate K)
  commutes' r := by
    change MvPolynomial.eval₂Hom (torusToL K).toRingHom _
        (algebraMap K (BC K) r) = algebraMap K (L K) r
    rw [show algebraMap K (BC K) r =
        MvPolynomial.C (LaurentPolynomial.C r) by rfl,
      MvPolynomial.eval₂Hom_C]
    exact (torusToL K).commutes r

@[simp] theorem inverse_X_zero : inverse K (MvPolynomial.X 0) = lowerCoordinate K := by
  simp [inverse]

@[simp] theorem inverse_X_one : inverse K (MvPolynomial.X 1) = upperCoordinate K := by
  simp [inverse]

@[simp] theorem inverse_C (x : LaurentPolynomial K) :
    inverse K (MvPolynomial.C x) = torusToL K x := by
  simp [inverse]

@[simp] theorem cellPoint_entry_zero_zero :
    (cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 0 0)) =
      (torusUnit K : BC K) := by
  rw [cellPoint_entry]
  simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem cellPoint_entry_zero_one :
    (cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 0 1)) =
      (torusUnit K : BC K) * MvPolynomial.X 1 := by
  rw [cellPoint_entry]
  simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem cellPoint_entry_one_zero :
    (cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 1 0)) =
      MvPolynomial.X 0 * (torusUnit K : BC K) := by
  rw [cellPoint_entry]
  simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem cellPoint_entry_one_one :
    (cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 1 1)) =
      MvPolynomial.X 0 * (torusUnit K : BC K) * MvPolynomial.X 1 +
        (((torusUnit K)⁻¹ : (BC K)ˣ) : BC K) := by
  rw [cellPoint_entry]
  simp [lowerPointMatrix, corootPointMatrix, upperPointMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem forward_upperLeftUnit :
    Units.map (forward K).toRingHom (upperLeftUnit K) = torusUnit K := by
  apply Units.ext
  change forward K (upperLeftUnit K : L K) = (torusUnit K : BC K)
  rw [upperLeftUnit_val, forward_algebraMap]
  exact cellPoint_entry_zero_zero K

theorem forward_upperLeftUnit_inv :
    forward K ((((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)) =
      (((torusUnit K)⁻¹ : (BC K)ˣ) : BC K) := by
  change ((Units.map (forward K).toRingHom ((upperLeftUnit K)⁻¹) : (BC K)ˣ) : BC K) = _
  rw [map_inv, forward_upperLeftUnit]

theorem forward_lowerCoordinate :
    forward K (lowerCoordinate K) = MvPolynomial.X 0 := by
  rw [lowerCoordinate, map_mul, localizedEntry, forward_algebraMap,
    cellPoint_entry_one_zero, forward_upperLeftUnit_inv]
  calc
    MvPolynomial.X 0 * (torusUnit K : BC K) *
        (((torusUnit K)⁻¹ : (BC K)ˣ) : BC K) =
      MvPolynomial.X 0 *
        ((torusUnit K : BC K) *
          (((torusUnit K)⁻¹ : (BC K)ˣ) : BC K)) := by ring
    _ = MvPolynomial.X 0 := by rw [Units.mul_inv, mul_one]

theorem forward_upperCoordinate :
    forward K (upperCoordinate K) = MvPolynomial.X 1 := by
  rw [upperCoordinate, map_mul, localizedEntry, forward_algebraMap,
    cellPoint_entry_zero_one, forward_upperLeftUnit_inv]
  calc
    (torusUnit K : BC K) * MvPolynomial.X 1 *
        (((torusUnit K)⁻¹ : (BC K)ˣ) : BC K) =
      MvPolynomial.X 1 *
        ((torusUnit K : BC K) *
          (((torusUnit K)⁻¹ : (BC K)ˣ) : BC K)) := by ring
    _ = MvPolynomial.X 1 := by rw [Units.mul_inv, mul_one]

theorem forward_comp_torusToL :
    (forward K).comp (torusToL K) =
      IsScalarTower.toAlgHom K (LaurentPolynomial K) (BC K) := by
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  rw [AlgHom.comp_apply, show AddMonoidAlgebra.single n (1 : K) =
      LaurentPolynomial.T n by rfl, torusToL_T]
  change ((Units.map (forward K).toRingHom (upperLeftUnit K ^ n) :
      (BC K)ˣ) : BC K) = _
  rw [map_zpow, forward_upperLeftUnit]
  have ht : torusUnit K ^ n =
      Units.map (algebraMap (LaurentPolynomial K) (BC K))
        ((LaurentPowerMap.tUnit K) ^ n) := by
    rw [torusUnit, map_zpow]
  rw [ht]
  change algebraMap (LaurentPolynomial K) (BC K)
      ((((LaurentPowerMap.tUnit K) ^ n : (LaurentPolynomial K)ˣ) :
        LaurentPolynomial K)) =
    algebraMap (LaurentPolynomial K) (BC K) (LaurentPolynomial.T n)
  rw [LaurentPowerMap.tUnit_zpow_val]

theorem forward_comp_inverse :
    (forward K).comp (inverse K) = AlgHom.id K (BC K) := by
  apply MvPolynomial.algHom_ext'
  · refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
    intro n
    rw [show AddMonoidAlgebra.single n (1 : K) =
      LaurentPolynomial.T n by rfl]
    change forward K (inverse K (MvPolynomial.C (LaurentPolynomial.T n))) =
      MvPolynomial.C (LaurentPolynomial.T n)
    rw [inverse_C]
    exact congrArg (fun f : LaurentPolynomial K →ₐ[K] BC K =>
      f (LaurentPolynomial.T n)) (forward_comp_torusToL K)
  · intro i
    fin_cases i
    · change forward K (inverse K (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [inverse_X_zero, forward_lowerCoordinate]
    · change forward K (inverse K (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [inverse_X_one, forward_upperCoordinate]

theorem inverse_torusUnit :
    inverse K (torusUnit K : BC K) = (upperLeftUnit K : L K) := by
  rw [torusUnit_val]
  change inverse K (MvPolynomial.C (LaurentPolynomial.T 1)) = _
  rw [inverse_C, torusToL_T, zpow_one]

theorem inverse_torusUnit_inv :
    inverse K ((((torusUnit K)⁻¹ : (BC K)ˣ) : BC K)) =
      (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) := by
  change ((Units.map (inverse K).toRingHom ((torusUnit K)⁻¹) : (L K)ˣ) : L K) = _
  rw [map_inv]
  have h : Units.map (inverse K).toRingHom (torusUnit K) = upperLeftUnit K := by
    apply Units.ext
    exact inverse_torusUnit K
  rw [h]

@[simp] theorem inverse_cellPoint_entry_zero_zero :
    inverse K ((cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 0 0))) =
      localizedEntry K 0 0 := by
  rw [cellPoint_entry_zero_zero, inverse_torusUnit,
    localizedEntry_zero_zero]

@[simp] theorem inverse_cellPoint_entry_zero_one :
    inverse K ((cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 0 1))) =
      localizedEntry K 0 1 := by
  rw [cellPoint_entry_zero_one, map_mul, inverse_torusUnit,
    inverse_X_one, upperCoordinate]
  calc
    (upperLeftUnit K : L K) *
        (localizedEntry K 0 1 *
          (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)) =
      localizedEntry K 0 1 *
        ((upperLeftUnit K : L K) *
          (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)) := by ring
    _ = localizedEntry K 0 1 := by rw [Units.mul_inv, mul_one]

@[simp] theorem inverse_cellPoint_entry_one_zero :
    inverse K ((cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 1 0))) =
      localizedEntry K 1 0 := by
  rw [cellPoint_entry_one_zero, map_mul, inverse_X_zero,
    inverse_torusUnit, lowerCoordinate]
  calc
    localizedEntry K 1 0 *
        (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) *
        (upperLeftUnit K : L K) =
      localizedEntry K 1 0 *
        ((((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) *
          (upperLeftUnit K : L K)) := by ring
    _ = localizedEntry K 1 0 := by rw [Units.inv_mul, mul_one]

noncomputable def localizedUniversalPoint :
    (specialLinear K).toAffineGroup.Points (L K) :=
  AffineGroupHopf.Points.ofAlgHom
    (IsScalarTower.toAlgHom K (S K) (L K))

theorem localizedUniversalPoint_matrix_entry (i j : Fin 2) :
    specialLinearMatrix K (localizedUniversalPoint K) i j =
      localizedEntry K i j := by
  rfl

theorem localizedEntries_det :
    localizedEntry K 0 0 * localizedEntry K 1 1 -
      localizedEntry K 0 1 * localizedEntry K 1 0 = 1 := by
  have h := specialLinearMatrix_det K (localizedUniversalPoint K)
  rw [Matrix.det_fin_two] at h
  simpa only [localizedUniversalPoint_matrix_entry] using! h

@[simp] theorem inverse_cellPoint_entry_one_one :
    inverse K ((cellPoint K : S K →ₐ[K] BC K)
        ((specialLinear K).inclusion
          (GeneralLinearCoordinate.entry (Fin 2) K 1 1))) =
      localizedEntry K 1 1 := by
  rw [cellPoint_entry_one_one, map_add, map_mul, map_mul,
    inverse_X_zero, inverse_torusUnit, inverse_X_one,
    inverse_torusUnit_inv, lowerCoordinate, upperCoordinate]
  have hmul : localizedEntry K 0 0 *
      (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) = 1 := by
    rw [localizedEntry_zero_zero, Units.mul_inv]
  have hinvmul : (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) *
      (upperLeftUnit K : L K) = 1 := Units.inv_mul (upperLeftUnit K)
  have hdet := localizedEntries_det K
  calc
    (localizedEntry K 1 0 *
          (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)) *
        (upperLeftUnit K : L K) *
        (localizedEntry K 0 1 *
          (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)) +
        (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) =
      localizedEntry K 1 0 *
          ((((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) *
            (upperLeftUnit K : L K)) * localizedEntry K 0 1 *
          (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) +
        (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) := by ring
    _ = localizedEntry K 1 0 * localizedEntry K 0 1 *
          (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) +
        (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) := by rw [hinvmul, mul_one]
    _ = (localizedEntry K 0 1 * localizedEntry K 1 0 + 1) *
        (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) := by ring
    _ = (localizedEntry K 0 0 * localizedEntry K 1 1) *
        (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) := by
          congr 1
          linear_combination -hdet
    _ = localizedEntry K 1 1 := by
      calc
        localizedEntry K 0 0 * localizedEntry K 1 1 *
            (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K) =
          (localizedEntry K 0 0 *
            (((upperLeftUnit K)⁻¹ : (L K)ˣ) : L K)) *
            localizedEntry K 1 1 := by ring
        _ = localizedEntry K 1 1 := by rw [hmul, one_mul]

theorem inverse_comp_cellPoint :
    (inverse K).comp (cellPoint K : S K →ₐ[K] BC K) =
      IsScalarTower.toAlgHom K (S K) (L K) := by
  apply Ideal.Quotient.algHom_ext K
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  fin_cases i <;> fin_cases j
  · exact inverse_cellPoint_entry_zero_zero K
  · exact inverse_cellPoint_entry_zero_one K
  · exact inverse_cellPoint_entry_one_zero K
  · exact inverse_cellPoint_entry_one_one K

theorem inverse_comp_forward :
    (inverse K).comp (forward K) = AlgHom.id K (L K) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (upperLeft K))
  apply AlgHom.ext
  intro x
  change inverse K (forward K (algebraMap (S K) (L K) x)) =
    algebraMap (S K) (L K) x
  rw [forward_algebraMap]
  exact congrArg (fun f : S K →ₐ[K] L K => f x)
    (inverse_comp_cellPoint K)

/-- The actual rank-one big-cell coordinate theorem:
`O(SL₂)[a⁻¹] ≅ K[l,t,t⁻¹,u]`, with the forward map induced by the
represented product `U⁻ T U⁺`. -/
noncomputable def bigCellAlgEquiv : L K ≃ₐ[K] BC K :=
  AlgEquiv.ofAlgHom (forward K) (inverse K)
    (forward_comp_inverse K) (inverse_comp_forward K)

end BigCellCoordinate
end StandardGL2RankOne
end VasiuICM
