import RequestProject.Vasiu.GL2AdjointFppfCharts

/-!
# Principal charts for the represented quotient `GL₂ → PGL₂`

The second invariant principal chart is explicitly a Laurent extension.  Its
normalization uses the upper-right universal coordinate and the lower-left
inverse coordinate, whose product is the negative of `chartV`.
-/

namespace VasiuICM
namespace GL2Adjoint

open scoped TensorProduct

local notation "A" => pgl2.Coord
local notation "B" => gl2.Coord
local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ
local notation "AV" => Localization.Away chartV
local notation "UG" =>
  GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

local notation "BV" => Localization.Away (adjointQuotientAlgHom chartV)

noncomputable def chartVMap : AV →ₐ[ℚ] BV :=
  Localization.awayMapₐ adjointQuotientAlgHom chartV

noncomputable def totalVAlgHom : B →ₐ[ℚ] BV :=
  IsScalarTower.toAlgHom ℚ B BV

@[simp]
theorem totalVAlgHom_apply (x : B) :
    totalVAlgHom x = algebraMap B BV x := rfl

theorem chartVMap_injective : Function.Injective chartVMap :=
  IsLocalization.Away.mapₐ_injective_of_injective chartV
    adjointQuotient_isSchematicallyDominant

@[simp]
theorem chartVMap_algebraMap (x : A) :
    chartVMap (algebraMap A AV x) =
      algebraMap B BV (adjointQuotient x) := by
  unfold chartVMap Localization.awayMapₐ IsLocalization.Away.mapₐ
  exact IsLocalization.map_eq
    (R := A) (S := AV) (P := B) (Q := BV)
    (M := Submonoid.powers chartV)
    (T := Submonoid.powers (adjointQuotientAlgHom chartV))
    (g := adjointQuotientAlgHom.toRingHom)
    (by
      rintro y ⟨n, rfl⟩
      exact ⟨n, by simp⟩) x

theorem total_chartV_isUnit :
    IsUnit (algebraMap B BV (adjointQuotientAlgHom chartV)) :=
  IsLocalization.Away.algebraMap_isUnit (adjointQuotientAlgHom chartV)

theorem total_b_isUnit :
    IsUnit (algebraMap B BV (UG 0 1)) := by
  have hv := total_chartV_isUnit
  change IsUnit (algebraMap B BV (adjointQuotient chartV)) at hv
  rw [adjointQuotient_chartV, map_neg, IsUnit.neg_iff, map_mul] at hv
  exact (IsUnit.mul_iff.mp hv).1

theorem total_gamma_isUnit :
    IsUnit (algebraMap B BV ((UG⁻¹) 1 0)) := by
  have hv := total_chartV_isUnit
  change IsUnit (algebraMap B BV (adjointQuotient chartV)) at hv
  rw [adjointQuotient_chartV, map_neg, IsUnit.neg_iff, map_mul] at hv
  exact (IsUnit.mul_iff.mp hv).2

noncomputable def totalBUnit : BVˣ := total_b_isUnit.unit

noncomputable def totalGammaUnit : BVˣ := total_gamma_isUnit.unit

@[simp]
theorem totalBUnit_val :
    (totalBUnit : BV) = algebraMap B BV (UG 0 1) :=
  IsUnit.unit_spec _

@[simp]
theorem totalGammaUnit_val :
    (totalGammaUnit : BV) = algebraMap B BV ((UG⁻¹) 1 0) :=
  IsUnit.unit_spec _

@[simp]
theorem chartVMap_adjointEntry (i j : Fin 3) :
    chartVMap (algebraMap A AV (adjointEntry i j)) =
      totalVAlgHom (universalAdjointMatrix i j) := by
  rw [chartVMap_algebraMap, adjointQuotient_adjointEntry]
  rfl

@[simp]
theorem chartVMap_half_adjointEntry_20 :
    chartVMap ((2 : ℚ)⁻¹ • algebraMap A AV (adjointEntry 2 0)) =
      totalVAlgHom (UG 1 0 * (UG⁻¹) 0 0) := by
  rw [map_smul, chartVMap_adjointEntry, ← map_smul totalVAlgHom,
    half_universalAdjointMatrix_20]

@[simp]
theorem chartVMap_half_adjointEntry_10 :
    chartVMap ((2 : ℚ)⁻¹ • algebraMap A AV (adjointEntry 1 0)) =
      totalVAlgHom (UG 0 0 * (UG⁻¹) 0 1) := by
  rw [map_smul, chartVMap_adjointEntry, ← map_smul totalVAlgHom,
    half_universalAdjointMatrix_10]

theorem universalAdjointMatrix_12 :
    universalAdjointMatrix 1 2 = UG 0 1 * (UG⁻¹) 0 1 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate UG
    ((sl2CoordLinearEquiv _).symm (Pi.single 2 1))).1 0 1 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 2 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 1) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_21 :
    universalAdjointMatrix 2 1 = UG 1 0 * (UG⁻¹) 1 0 := by
  rw [universalAdjointMatrix, representation_apply_eq_coord]
  change (conjugate UG
    ((sl2CoordLinearEquiv _).symm (Pi.single 1 1))).1 1 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((sl2CoordLinearEquiv C2).symm (Pi.single 1 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 1 0) = _
  simp [sl2CoordLinearEquiv, Matrix.mul_apply, Fin.sum_univ_two, Pi.single]

theorem half_universalAdjointMatrix_20_eq_neg :
    (2 : ℚ)⁻¹ • universalAdjointMatrix 2 0 =
      -(UG 1 1 * (UG⁻¹) 1 0) := by
  rw [half_universalAdjointMatrix_20]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hmul := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M 1 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [eq_neg_iff_add_eq_zero]
  exact hmul

theorem neg_half_universalAdjointMatrix_10 :
    -((2 : ℚ)⁻¹ • universalAdjointMatrix 1 0) =
      UG 0 1 * (UG⁻¹) 1 1 := by
  rw [half_universalAdjointMatrix_10]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hmul := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 1) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [neg_eq_iff_add_eq_zero]
  exact hmul

noncomputable def baseVUnit : AVˣ :=
  (IsLocalization.Away.algebraMap_isUnit chartV).unit

@[simp]
theorem baseVUnit_val : (baseVUnit : AV) = algebraMap A AV chartV :=
  IsUnit.unit_spec _

noncomputable def mappedBaseVUnit : BVˣ :=
  Units.map chartVMap.toRingHom baseVUnit

@[simp]
theorem chartVMap_baseVUnit_inv :
    chartVMap (↑(baseVUnit⁻¹) : AV) =
      (↑(mappedBaseVUnit⁻¹) : BV) := rfl

theorem mappedBaseVUnit_val :
    (mappedBaseVUnit : BV) =
      totalVAlgHom (-(UG 0 1 * (UG⁻¹) 1 0)) := by
  change chartVMap (baseVUnit : AV) = _
  rw [baseVUnit_val, chartVMap_algebraMap, adjointQuotient_chartV]
  rfl

theorem mappedBaseVUnit_val_expanded :
    (mappedBaseVUnit : BV) =
      -(algebraMap B BV (UG 0 1) *
        algebraMap B BV ((UG⁻¹) 1 0)) := by
  rw [mappedBaseVUnit_val, map_neg, map_mul]
  rfl

theorem mappedBaseVUnit_eq_neg_mul :
    mappedBaseVUnit = -(totalBUnit * totalGammaUnit) := by
  apply Units.ext
  simp [mappedBaseVUnit_val_expanded]

noncomputable def normalizedV : Matrix (Fin 2) (Fin 2) AV :=
  !![-(algebraMap A AV (adjointEntry 0 1) *
        (↑(baseVUnit⁻¹) : AV)),
      1;
     -(algebraMap A AV (adjointEntry 2 1) *
        (↑(baseVUnit⁻¹) : AV)),
      ((2 : ℚ)⁻¹ • algebraMap A AV (adjointEntry 2 0)) *
        (↑(baseVUnit⁻¹) : AV)]

noncomputable def normalizedVInv : Matrix (Fin 2) (Fin 2) AV :=
  !![algebraMap A AV (adjointEntry 0 2),
      algebraMap A AV (adjointEntry 1 2);
     -algebraMap A AV chartV,
      -((2 : ℚ)⁻¹ • algebraMap A AV (adjointEntry 1 0))]

theorem cancel_totalGammaUnit (x : BV) :
    x * (totalGammaUnit : BV) *
        ((↑(totalGammaUnit⁻¹) : BV) * (↑(totalBUnit⁻¹) : BV)) =
      (↑(totalBUnit⁻¹) : BV) * x := by
  calc
    x * (totalGammaUnit : BV) *
        ((↑(totalGammaUnit⁻¹) : BV) * (↑(totalBUnit⁻¹) : BV)) =
      x * ((totalGammaUnit : BV) * (↑(totalGammaUnit⁻¹) : BV)) *
        (↑(totalBUnit⁻¹) : BV) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]; ring

theorem chartVMap_normalizedV (i j : Fin 2) :
    chartVMap (normalizedV i j) =
      (↑(totalBUnit⁻¹) : BV) * algebraMap B BV (UG i j) := by
  fin_cases i <;> fin_cases j
  · simp [normalizedV, adjointQuotient_adjointEntry,
      universalAdjointMatrix_01, chartVMap_baseVUnit_inv,
      mappedBaseVUnit_eq_neg_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← totalGammaUnit_val]
    exact cancel_totalGammaUnit _
  · simp [normalizedV]
    calc
      1 = (↑(totalBUnit⁻¹) : BV) * (totalBUnit : BV) :=
        (Units.inv_mul totalBUnit).symm
      _ = _ := by rw [totalBUnit_val]; rfl
  · simp [normalizedV, adjointQuotient_adjointEntry,
      universalAdjointMatrix_21, chartVMap_baseVUnit_inv,
      mappedBaseVUnit_eq_neg_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← totalGammaUnit_val]
    exact cancel_totalGammaUnit _
  · simp [normalizedV, chartVMap_baseVUnit_inv,
      mappedBaseVUnit_eq_neg_mul]
    rw [← smul_mul_assoc, adjointQuotient_adjointEntry]
    change -(((2 : ℚ)⁻¹ • totalVAlgHom
      (universalAdjointMatrix 2 0)) *
        ((↑(totalGammaUnit⁻¹) : BV) *
          (↑(totalBUnit⁻¹) : BV))) = _
    rw [← map_smul totalVAlgHom, half_universalAdjointMatrix_20_eq_neg,
      map_neg, map_mul]
    simp only [totalVAlgHom_apply]
    rw [← totalGammaUnit_val]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    simp only [neg_mul, neg_neg]
    exact cancel_totalGammaUnit _

theorem chartVMap_normalizedVInv (i j : Fin 2) :
    chartVMap (normalizedVInv i j) =
      (totalBUnit : BV) * algebraMap B BV ((UG⁻¹) i j) := by
  fin_cases i <;> fin_cases j
  · simp [normalizedVInv, adjointQuotient_adjointEntry,
      universalAdjointMatrix_02]
  · simp [normalizedVInv, adjointQuotient_adjointEntry,
      universalAdjointMatrix_12]
  · simp [normalizedVInv, adjointQuotient_chartV]
  · simp [normalizedVInv, adjointQuotient_adjointEntry]
    change -((2 : ℚ)⁻¹ • totalVAlgHom
      (universalAdjointMatrix 1 0)) = _
    rw [← map_smul totalVAlgHom, ← map_neg,
      neg_half_universalAdjointMatrix_10, map_mul]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rfl

theorem normalizedV_mul_normalizedVInv :
    normalizedV * normalizedVInv = 1 := by
  ext i j
  apply chartVMap_injective
  have hmap_one_entry :
      chartVMap ((1 : Matrix (Fin 2) (Fin 2) AV) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    chartVMap_normalizedV, chartVMap_normalizedVInv]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hentry := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M i j) hmat
  have hentry' := congrArg totalVAlgHom hentry
  have hentry'' :
      (∑ x, algebraMap B BV (UG i x) *
          algebraMap B BV ((UG⁻¹) x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        totalVAlgHom_apply] using hentry'
  calc
    (∑ x, ((↑(totalBUnit⁻¹) : BV) * algebraMap B BV (UG i x)) *
        ((totalBUnit : BV) * algebraMap B BV ((UG⁻¹) x j))) =
      ∑ x, algebraMap B BV (UG i x) *
        algebraMap B BV ((UG⁻¹) x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((↑(totalBUnit⁻¹) : BV) * algebraMap B BV (UG i x)) *
                ((totalBUnit : BV) * algebraMap B BV ((UG⁻¹) x j)) =
              ((↑(totalBUnit⁻¹) : BV) * (totalBUnit : BV)) *
                (algebraMap B BV (UG i x) *
                  algebraMap B BV ((UG⁻¹) x j)) := by ring
            _ = _ := by rw [Units.inv_mul, one_mul]
    _ = if i = j then 1 else 0 := hentry''

theorem normalizedVInv_mul_normalizedV :
    normalizedVInv * normalizedV = 1 := by
  ext i j
  apply chartVMap_injective
  have hmap_one_entry :
      chartVMap ((1 : Matrix (Fin 2) (Fin 2) AV) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    chartVMap_normalizedV, chartVMap_normalizedVInv]
  have hmat :
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
          Matrix (Fin 2) (Fin 2) C2) *
        (UG : Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG⁻¹ * UG = 1 by simp)
  have hentry := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M i j) hmat
  have hentry' := congrArg totalVAlgHom hentry
  have hentry'' :
      (∑ x, algebraMap B BV ((UG⁻¹) i x) *
          algebraMap B BV (UG x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        totalVAlgHom_apply] using hentry'
  calc
    (∑ x, ((totalBUnit : BV) * algebraMap B BV ((UG⁻¹) i x)) *
        ((↑(totalBUnit⁻¹) : BV) * algebraMap B BV (UG x j))) =
      ∑ x, algebraMap B BV ((UG⁻¹) i x) *
        algebraMap B BV (UG x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((totalBUnit : BV) * algebraMap B BV ((UG⁻¹) i x)) *
                ((↑(totalBUnit⁻¹) : BV) * algebraMap B BV (UG x j)) =
              ((totalBUnit : BV) * (↑(totalBUnit⁻¹) : BV)) *
                (algebraMap B BV ((UG⁻¹) i x) *
                  algebraMap B BV (UG x j)) := by ring
            _ = _ := by rw [Units.mul_inv, one_mul]
    _ = if i = j then 1 else 0 := hentry''

/-- The normalized matrix is an actual `GL₂` point on the `U`-chart. -/
noncomputable def normalizedVUnit :
    Matrix.GeneralLinearGroup (Fin 2) AV :=
  Matrix.GeneralLinearGroup.mk'' normalizedV
    (Matrix.isUnit_det_of_right_inverse normalizedV_mul_normalizedVInv)

@[simp]
theorem normalizedVUnit_apply (i j : Fin 2) :
    normalizedVUnit i j = normalizedV i j := rfl

theorem normalizedVUnit_inv_val :
    (((normalizedVUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AV) :
        Matrix (Fin 2) (Fin 2) AV)) = normalizedVInv := by
  have hinv_mul :
      (((normalizedVUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AV) :
          Matrix (Fin 2) (Fin 2) AV)) * normalizedV = 1 := by
    exact congrArg Units.val
      (show normalizedVUnit⁻¹ * normalizedVUnit = 1 by simp)
  calc
    (((normalizedVUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AV) :
        Matrix (Fin 2) (Fin 2) AV)) =
        (((normalizedVUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AV) :
          Matrix (Fin 2) (Fin 2) AV)) * 1 := by rw [mul_one]
    _ = (((normalizedVUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AV) :
          Matrix (Fin 2) (Fin 2) AV)) *
        (normalizedV * normalizedVInv) := by
          rw [normalizedV_mul_normalizedVInv]
    _ = ((((normalizedVUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AV) :
          Matrix (Fin 2) (Fin 2) AV)) * normalizedV) *
        normalizedVInv := by rw [Matrix.mul_assoc]
    _ = normalizedVInv := by rw [hinv_mul, one_mul]

@[simp]
theorem normalizedVUnit_inv_apply (i j : Fin 2) :
    normalizedVUnit⁻¹ i j = normalizedVInv i j := by
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) AV => M i j)
    normalizedVUnit_inv_val

local notation "LV" => LaurentPolynomial AV

noncomputable local instance chartVAlgebra : Algebra AV BV :=
  chartVMap.toRingHom.toAlgebra

local instance chartVScalarTower : IsScalarTower ℚ AV BV :=
  IsScalarTower.of_algebraMap_eq fun r => (chartVMap.commutes r).symm

local instance polynomialLaurentVScalarTower :
    IsScalarTower AV (Polynomial AV) LV :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change LaurentPolynomial.C r =
      Polynomial.toLaurent (Polynomial.C r)
    rw [Polynomial.toLaurent_C]

/-- Reinsert the scalar coordinate `T` into the normalized matrix. -/
noncomputable def reconstructedVUnit :
    Matrix.GeneralLinearGroup (Fin 2) LV :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (LaurentPowerMap.tUnit AV) *
    Matrix.GeneralLinearGroup.map LaurentPolynomial.C normalizedVUnit

@[simp]
theorem reconstructedVUnit_apply (i j : Fin 2) :
    reconstructedVUnit i j =
      LaurentPolynomial.T 1 * LaurentPolynomial.C (normalizedV i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [reconstructedVUnit, Matrix.mul_apply, Fin.sum_univ_two,
      LaurentPowerMap.tUnit]

@[simp]
theorem reconstructedVUnit_inv_apply (i j : Fin 2) :
    reconstructedVUnit⁻¹ i j =
      LaurentPolynomial.T (-1) * LaurentPolynomial.C (normalizedVInv i j) := by
  have hrecon : reconstructedVUnit⁻¹ =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C (normalizedVUnit⁻¹) *
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          ((LaurentPowerMap.tUnit AV)⁻¹) := by
    rw [reconstructedVUnit, mul_inv_rev]
    rw [← Matrix.GeneralLinearGroup.map_inv]
    rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))
      (LaurentPowerMap.tUnit AV)]
  rw [hrecon, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
      normalizedVUnit_inv_apply]
  all_goals
    simp [Matrix.GeneralLinearGroup.scalar, LaurentPowerMap.tUnit]

/-- Evaluation `T ↦ b` from the Laurent chart model to localized `GL₂`. -/
noncomputable def laurentToBV : LV →ₐ[AV] BV where
  toRingHom := LaurentPolynomial.eval₂ chartVMap.toRingHom totalBUnit
  commutes' r := by
    change LaurentPolynomial.eval₂ chartVMap.toRingHom totalBUnit
        (LaurentPolynomial.C r) = chartVMap r
    exact LaurentPolynomial.eval₂_C chartVMap.toRingHom totalBUnit r

@[simp]
theorem laurentToBV_C (r : AV) :
    laurentToBV (LaurentPolynomial.C r) = chartVMap r := by
  change LaurentPolynomial.eval₂ chartVMap.toRingHom totalBUnit
      (LaurentPolynomial.C r) = chartVMap r
  exact LaurentPolynomial.eval₂_C chartVMap.toRingHom totalBUnit r

@[simp]
theorem laurentToBV_T :
    laurentToBV (LaurentPolynomial.T 1) = (totalBUnit : BV) := by
  change LaurentPolynomial.eval₂ chartVMap.toRingHom totalBUnit
      (LaurentPolynomial.T 1) = (totalBUnit : BV)
  simp

/-- The reconstructed matrix defines a point of represented `GL₂`. -/
noncomputable def reconstructedVPoint : B →ₐ[ℚ] LV :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ reconstructedVUnit

theorem laurentToBV_reconstructedVPoint :
    (laurentToBV.restrictScalars ℚ).comp reconstructedVPoint = totalVAlgHom := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, reconstructedVPoint,
    GeneralLinearCoordinate.pointOfMatrix_entry, reconstructedVUnit_apply]
  rw [map_mul]
  change laurentToBV (LaurentPolynomial.T 1) *
      laurentToBV (LaurentPolynomial.C (normalizedV i j)) = _
  simp only [laurentToBV_T, laurentToBV_C]
  rw [chartVMap_normalizedV]
  change (totalBUnit : BV) * ((↑(totalBUnit⁻¹) : BV) *
      algebraMap B BV (UG i j)) = algebraMap B BV (UG i j)
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem reconstructedVPoint_universalInverse (i j : Fin 2) :
    reconstructedVPoint ((UG⁻¹) i j) = reconstructedVUnit⁻¹ i j := by
  have hmap :
      Matrix.GeneralLinearGroup.map reconstructedVPoint.toRingHom UG =
        reconstructedVUnit := by
    apply Matrix.GeneralLinearGroup.ext
    intro r s
    rw [Matrix.GeneralLinearGroup.map_apply,
      GeneralLinearCoordinate.universalMatrixUnit_apply]
    change reconstructedVPoint
        (GeneralLinearCoordinate.entry (Fin 2) ℚ r s) = reconstructedVUnit r s
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
      reconstructedVUnit r s
  calc
    reconstructedVPoint ((UG⁻¹) i j) =
        Matrix.GeneralLinearGroup.map reconstructedVPoint.toRingHom UG⁻¹ i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = (Matrix.GeneralLinearGroup.map reconstructedVPoint.toRingHom UG)⁻¹ i j := by
          rw [Matrix.GeneralLinearGroup.map_inv]
    _ = reconstructedVUnit⁻¹ i j := by rw [hmap]

theorem reconstructedVPoint_chartV :
    reconstructedVPoint (adjointQuotientAlgHom chartV) =
      LaurentPolynomial.C (algebraMap A AV chartV) := by
  change reconstructedVPoint (adjointQuotient chartV) = _
  rw [adjointQuotient_chartV, map_neg, map_mul]
  rw [show reconstructedVPoint (UG 0 1) = reconstructedVUnit 0 1 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
      reconstructedVUnit 0 1]
  rw [reconstructedVPoint_universalInverse]
  rw [reconstructedVUnit_apply, reconstructedVUnit_inv_apply]
  simp [normalizedV, normalizedVInv]

theorem reconstructedVPoint_chartV_isUnit :
    IsUnit (reconstructedVPoint (adjointQuotientAlgHom chartV)) := by
  rw [reconstructedVPoint_chartV]
  exact IsUnit.map LaurentPolynomial.C
    (IsLocalization.Away.algebraMap_isUnit chartV)

/-- Extend the reconstructed point from `GL₂` to its localized `V`-chart. -/
noncomputable def bvToLaurentQ : BV →ₐ[ℚ] LV :=
  IsLocalization.liftAlgHom (M := Submonoid.powers
      (adjointQuotientAlgHom chartV))
    (f := reconstructedVPoint) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact reconstructedVPoint_chartV_isUnit.pow n)

@[simp]
theorem bvToLaurentQ_algebraMap (x : B) :
    bvToLaurentQ (algebraMap B BV x) = reconstructedVPoint x := by
  exact IsLocalization.lift_eq _ x

theorem laurentToBV_comp_bvToLaurentQ :
    (laurentToBV.restrictScalars ℚ).comp bvToLaurentQ = AlgHom.id ℚ BV := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (adjointQuotientAlgHom chartV))
  apply AlgHom.ext
  intro x
  change laurentToBV (bvToLaurentQ (algebraMap B BV x)) =
    algebraMap B BV x
  rw [bvToLaurentQ_algebraMap]
  exact congrArg (fun f : B →ₐ[ℚ] BV => f x)
    laurentToBV_reconstructedVPoint

noncomputable def totalVUniversalMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) BV :=
  Matrix.GeneralLinearGroup.map (algebraMap B BV) UG

theorem map_normalizedVUnit :
    Matrix.GeneralLinearGroup.map chartVMap.toRingHom normalizedVUnit =
      Matrix.GeneralLinearGroup.scalar (Fin 2) totalBUnit⁻¹ *
        totalVUniversalMatrixUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply, normalizedVUnit_apply]
  change chartVMap (normalizedV i j) = _
  rw [chartVMap_normalizedV]
  fin_cases i <;> fin_cases j <;>
    simp [totalVUniversalMatrixUnit, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def localizedVAdjointMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 3) AV :=
  Matrix.GeneralLinearGroup.map (algebraMap A AV) adjointImageMatrixUnit

@[simp]
theorem localizedVAdjointMatrixUnit_apply (i j : Fin 3) :
    localizedVAdjointMatrixUnit i j =
      algebraMap A AV (adjointEntry i j) := by
  rw [localizedVAdjointMatrixUnit, Matrix.GeneralLinearGroup.map_apply,
    adjointImageMatrixUnit_apply]

theorem normalizedVUnit_representation :
    representation AV normalizedVUnit = localizedVAdjointMatrixUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply chartVMap_injective
  calc
    chartVMap (representation AV normalizedVUnit i j) =
        Matrix.GeneralLinearGroup.map chartVMap.toRingHom
          (representation AV normalizedVUnit) i j := by
            rw [Matrix.GeneralLinearGroup.map_apply]
            rfl
    _ = representation BV
          (Matrix.GeneralLinearGroup.map chartVMap.toRingHom normalizedVUnit) i j := by
            rw [representation_map]
    _ = representation BV
          (Matrix.GeneralLinearGroup.scalar (Fin 2) totalBUnit⁻¹ *
            totalVUniversalMatrixUnit) i j := by rw [map_normalizedVUnit]
    _ = (representation BV
          (Matrix.GeneralLinearGroup.scalar (Fin 2) totalBUnit⁻¹) *
            representation BV totalVUniversalMatrixUnit) i j := by
              rw [map_mul]
    _ = representation BV totalVUniversalMatrixUnit i j := by
          rw [representation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map (algebraMap B BV)
          universalAdjointMatrix i j := by
            rw [totalVUniversalMatrixUnit, representation_map]
            rfl
    _ = totalVAlgHom (universalAdjointMatrix i j) := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = chartVMap (algebraMap A AV (adjointEntry i j)) := by
          rw [chartVMap_adjointEntry]
    _ = chartVMap (localizedVAdjointMatrixUnit i j) := by
          rw [localizedVAdjointMatrixUnit_apply]

theorem reconstructedVUnit_representation :
    representation LV reconstructedVUnit =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C
        localizedVAdjointMatrixUnit := by
  calc
    representation LV reconstructedVUnit =
        representation LV
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (LaurentPowerMap.tUnit AV) *
            Matrix.GeneralLinearGroup.map LaurentPolynomial.C
              normalizedVUnit) := rfl
    _ = representation LV
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (LaurentPowerMap.tUnit AV)) *
        representation LV
          (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            normalizedVUnit) := by rw [map_mul]
    _ = representation LV
          (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            normalizedVUnit) := by rw [representation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map LaurentPolynomial.C
          (representation AV normalizedVUnit) := by rw [representation_map]
    _ = _ := by rw [normalizedVUnit_representation]

theorem reconstructedVPoint_universalMatrixUnit :
    Matrix.GeneralLinearGroup.map reconstructedVPoint.toRingHom UG =
      reconstructedVUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change reconstructedVPoint
      (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = reconstructedVUnit i j
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
    reconstructedVUnit i j

theorem reconstructedVPoint_universalAdjointMatrix (i j : Fin 3) :
    reconstructedVPoint (universalAdjointMatrix i j) =
      representation LV reconstructedVUnit i j := by
  calc
    reconstructedVPoint (universalAdjointMatrix i j) =
        Matrix.GeneralLinearGroup.map reconstructedVPoint.toRingHom
          universalAdjointMatrix i j := by
            rw [Matrix.GeneralLinearGroup.map_apply]
            rfl
    _ = representation LV
          (Matrix.GeneralLinearGroup.map reconstructedVPoint.toRingHom UG) i j := by
            rw [representation_map]
            rfl
    _ = _ := by rw [reconstructedVPoint_universalMatrixUnit]

noncomputable def reconstructedVAdjointAlgHom : A →ₐ[ℚ] LV :=
  reconstructedVPoint.comp adjointQuotientAlgHom

noncomputable def localizedVCoefficientAlgHom : A →ₐ[ℚ] LV :=
  (IsScalarTower.toAlgHom ℚ AV LV).comp
    (IsScalarTower.toAlgHom ℚ A AV)

theorem reconstructedVAdjointAlgHom_eq_localizedCoefficient :
    reconstructedVAdjointAlgHom = localizedVCoefficientAlgHom := by
  have hcomp :
      reconstructedVAdjointAlgHom.comp
          (AlgHomClass.toAlgHom adjointImageInclusion) =
        localizedVCoefficientAlgHom.comp
          (AlgHomClass.toAlgHom adjointImageInclusion) := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    change reconstructedVPoint
        (adjointQuotient (adjointImageInclusion
          (GeneralLinearCoordinate.entry (Fin 3) ℚ i j))) =
      LaurentPolynomial.C (algebraMap A AV
        (adjointImageInclusion
          (GeneralLinearCoordinate.entry (Fin 3) ℚ i j)))
    change reconstructedVPoint (adjointQuotient (adjointEntry i j)) =
      LaurentPolynomial.C (algebraMap A AV (adjointEntry i j))
    rw [adjointQuotient_adjointEntry,
      reconstructedVPoint_universalAdjointMatrix,
      reconstructedVUnit_representation,
      Matrix.GeneralLinearGroup.map_apply,
      localizedVAdjointMatrixUnit_apply]
  apply AlgHom.ext
  intro x
  have hsurj : Function.Surjective
      (adjointImageInclusion :
        GeneralLinearCoordinate.Coordinate (Fin 3) ℚ → A) := by
    change Function.Surjective
      (Ideal.Quotient.mkₐ ℚ adjointKernel.toIdeal)
    exact Ideal.Quotient.mk_surjective
  obtain ⟨y, rfl⟩ := hsurj x
  exact congrArg
    (fun f : GeneralLinearCoordinate.Coordinate (Fin 3) ℚ →ₐ[ℚ] LV => f y)
    hcomp

theorem bvToLaurentQ_chartVMap_algebraMap (x : A) :
    bvToLaurentQ (chartVMap (algebraMap A AV x)) =
      LaurentPolynomial.C (algebraMap A AV x) := by
  rw [chartVMap_algebraMap, bvToLaurentQ_algebraMap]
  exact congrArg (fun f : A →ₐ[ℚ] LV => f x)
    reconstructedVAdjointAlgHom_eq_localizedCoefficient

theorem bvToLaurentQ_comp_chartVMap :
    bvToLaurentQ.comp chartVMap = IsScalarTower.toAlgHom ℚ AV LV := by
  apply IsLocalization.algHom_ext (Submonoid.powers chartV)
  apply AlgHom.ext
  intro x
  change bvToLaurentQ (chartVMap (algebraMap A AV x)) =
    LaurentPolynomial.C (algebraMap A AV x)
  exact bvToLaurentQ_chartVMap_algebraMap x

/-- The inverse chart map, now with its genuine `AV`-algebra structure. -/
noncomputable def bvToLaurent : BV →ₐ[AV] LV where
  toRingHom := bvToLaurentQ.toRingHom
  commutes' r := by
    change bvToLaurentQ (chartVMap r) = LaurentPolynomial.C r
    exact congrArg (fun f : AV →ₐ[ℚ] LV => f r)
      bvToLaurentQ_comp_chartVMap

@[simp]
theorem bvToLaurent_algebraMap (x : B) :
    bvToLaurent (algebraMap B BV x) = reconstructedVPoint x :=
  bvToLaurentQ_algebraMap x

theorem bvToLaurent_totalBUnit :
    bvToLaurent (totalBUnit : BV) = LaurentPolynomial.T 1 := by
  rw [totalBUnit_val, bvToLaurent_algebraMap]
  rw [show reconstructedVPoint (UG 0 1) = reconstructedVUnit 0 1 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
      reconstructedVUnit 0 1]
  rw [reconstructedVUnit_apply]
  simp [normalizedV]

theorem bvToLaurent_comp_laurentToBV :
    bvToLaurent.comp laurentToBV = AlgHom.id AV LV := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial AV))
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply]
  have hX :
      (Algebra.algHom AV (Polynomial AV) LV) Polynomial.X =
        LaurentPolynomial.T 1 := by
    change algebraMap (Polynomial AV) LV Polynomial.X =
      LaurentPolynomial.T 1
    rw [LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
  rw [hX]
  change bvToLaurent (laurentToBV (LaurentPolynomial.T 1)) =
    LaurentPolynomial.T 1
  rw [laurentToBV_T, bvToLaurent_totalBUnit]

theorem laurentToBV_comp_bvToLaurent :
    laurentToBV.comp bvToLaurent = AlgHom.id AV BV := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : BV →ₐ[ℚ] BV => f x)
    laurentToBV_comp_bvToLaurentQ

/-- The second principal chart of `GL₂ → PGL₂` is a Laurent extension. -/
noncomputable def chartVAlgEquiv : LV ≃ₐ[AV] BV where
  toFun := laurentToBV
  invFun := bvToLaurent
  left_inv x := congrArg (fun f : LV →ₐ[AV] LV => f x)
    bvToLaurent_comp_laurentToBV
  right_inv x := congrArg (fun f : BV →ₐ[AV] BV => f x)
    laurentToBV_comp_bvToLaurent
  map_mul' := map_mul laurentToBV
  map_add' := map_add laurentToBV
  commutes' := laurentToBV.commutes

theorem chartV_faithfullyFlat : Module.FaithfullyFlat AV BV := by
  -- Mathlib v4.34: Laurent polynomials are a structure, so go through the coefficient equivalence.
  haveI : Module.FaithfullyFlat AV (ℤ →₀ AV) :=
    Module.FaithfullyFlat.finsupp (R := AV) ℤ
  letI : Module.FaithfullyFlat AV LV :=
    Module.FaithfullyFlat.of_linearEquiv AV (ℤ →₀ AV)
      (AddMonoidAlgebra.coeffLinearEquiv AV (S := AV) (M := ℤ))
  exact Module.FaithfullyFlat.of_linearEquiv AV LV
    chartVAlgEquiv.symm.toLinearEquiv

noncomputable local instance adjointQuotientVAlgebra : Algebra A B :=
  adjointQuotientAlgHom.toRingHom.toAlgebra

local instance adjointQuotientVScalarTower : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun r => (adjointQuotientAlgHom.commutes r).symm

local notation "TBV" => AV ⊗[A] B

noncomputable local instance tensorVRightAlgebra : Algebra B TBV :=
  Algebra.TensorProduct.rightAlgebra

noncomputable def tensorVToBVAlgEquiv : TBV ≃ₐ[B] BV :=
  IsLocalization.Away.tensorRightEquiv B chartV AV

theorem tensorVToBVAlgEquiv_algebraMap_AV (r : AV) :
    tensorVToBVAlgEquiv (algebraMap AV TBV r) = chartVMap r := by
  let f : AV →+* BV :=
    tensorVToBVAlgEquiv.toRingEquiv.toRingHom.comp (algebraMap AV TBV)
  have hf : f = chartVMap.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers chartV)
    ext x
    change tensorVToBVAlgEquiv
        (algebraMap AV TBV (algebraMap A AV x)) =
      chartVMap (algebraMap A AV x)
    calc
      tensorVToBVAlgEquiv
          (algebraMap AV TBV (algebraMap A AV x)) =
          tensorVToBVAlgEquiv
            (algebraMap B TBV (adjointQuotientAlgHom x)) := by
            congr 1
            change (algebraMap A AV x) ⊗ₜ[A] (1 : B) =
              (1 : AV) ⊗ₜ[A] algebraMap A B x
            rw [Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      _ = algebraMap B BV (adjointQuotientAlgHom x) :=
        tensorVToBVAlgEquiv.commutes _
      _ = chartVMap (algebraMap A AV x) :=
        (chartVMap_algebraMap x).symm
  exact congrArg (fun h : AV →+* BV => h r) hf

noncomputable def tensorVToBVLinearEquiv : TBV ≃ₗ[AV] BV where
  toFun := tensorVToBVAlgEquiv
  invFun := tensorVToBVAlgEquiv.symm
  left_inv := tensorVToBVAlgEquiv.left_inv
  right_inv := tensorVToBVAlgEquiv.right_inv
  map_add' := map_add tensorVToBVAlgEquiv
  map_smul' r x := by
    rw [RingHom.id_apply]
    change tensorVToBVAlgEquiv (r • x) =
      r • tensorVToBVAlgEquiv x
    rw [show r • x = algebraMap AV TBV r * x by
      exact Algebra.smul_def r x]
    rw [show r • tensorVToBVAlgEquiv x =
        algebraMap AV BV r * tensorVToBVAlgEquiv x by
      exact Algebra.smul_def r (tensorVToBVAlgEquiv x)]
    rw [map_mul, tensorVToBVAlgEquiv_algebraMap_AV]
    rfl

theorem chartV_baseChange_faithfullyFlat :
    Module.FaithfullyFlat AV TBV := by
  letI : Module.FaithfullyFlat AV BV := chartV_faithfullyFlat
  exact Module.FaithfullyFlat.of_linearEquiv AV BV
    tensorVToBVLinearEquiv

end GL2Adjoint
end VasiuICM
