import RequestProject.Vasiu.GL2AdjointFppf
import RequestProject.Verified.FlatCoverDescent

/-!
# Principal charts for the represented quotient `GL₂ → PGL₂`

The first invariant principal chart is explicitly a Laurent extension.  This
module constructs the normalized universal matrix, proves the resulting chart
algebra equivalence, and records faithful flatness before the two-chart descent
argument.
-/

namespace VasiuICM
namespace GL2Adjoint

open scoped TensorProduct

local notation "A" => pgl2.Coord
local notation "B" => gl2.Coord
local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ
local notation "AU" => Localization.Away chartU
local notation "UG" =>
  GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

noncomputable def adjointQuotientAlgHom : A →ₐ[ℚ] B :=
  AlgHomClass.toAlgHom adjointQuotient

local notation "BU" => Localization.Away (adjointQuotientAlgHom chartU)

noncomputable def chartUMap : AU →ₐ[ℚ] BU :=
  Localization.awayMapₐ adjointQuotientAlgHom chartU

noncomputable def totalAlgHom : B →ₐ[ℚ] BU :=
  IsScalarTower.toAlgHom ℚ B BU

@[simp]
theorem totalAlgHom_apply (x : B) :
    totalAlgHom x = algebraMap B BU x := rfl

theorem chartUMap_injective : Function.Injective chartUMap :=
  IsLocalization.Away.mapₐ_injective_of_injective chartU
    adjointQuotient_isSchematicallyDominant

@[simp]
theorem chartUMap_algebraMap (x : A) :
    chartUMap (algebraMap A AU x) =
      algebraMap B BU (adjointQuotient x) := by
  unfold chartUMap Localization.awayMapₐ IsLocalization.Away.mapₐ
  exact IsLocalization.map_eq
    (R := A) (S := AU) (P := B) (Q := BU)
    (M := Submonoid.powers chartU)
    (T := Submonoid.powers (adjointQuotientAlgHom chartU))
    (g := adjointQuotientAlgHom.toRingHom)
    (by
      rintro y ⟨n, rfl⟩
      exact ⟨n, by simp⟩) x

theorem total_chartU_isUnit :
    IsUnit (algebraMap B BU (adjointQuotientAlgHom chartU)) :=
  IsLocalization.Away.algebraMap_isUnit (adjointQuotientAlgHom chartU)

theorem total_a_isUnit :
    IsUnit (algebraMap B BU (UG 0 0)) := by
  have hu := total_chartU_isUnit
  change IsUnit (algebraMap B BU (adjointQuotient chartU)) at hu
  rw [adjointQuotient_chartU, map_mul] at hu
  exact (IsUnit.mul_iff.mp hu).1

theorem total_alpha_isUnit :
    IsUnit (algebraMap B BU ((UG⁻¹) 0 0)) := by
  have hu := total_chartU_isUnit
  change IsUnit (algebraMap B BU (adjointQuotient chartU)) at hu
  rw [adjointQuotient_chartU, map_mul] at hu
  exact (IsUnit.mul_iff.mp hu).2

noncomputable def totalAUnit : BUˣ := total_a_isUnit.unit

noncomputable def totalAlphaUnit : BUˣ := total_alpha_isUnit.unit

@[simp]
theorem totalAUnit_val :
    (totalAUnit : BU) = algebraMap B BU (UG 0 0) :=
  IsUnit.unit_spec _

@[simp]
theorem totalAlphaUnit_val :
    (totalAlphaUnit : BU) = algebraMap B BU ((UG⁻¹) 0 0) :=
  IsUnit.unit_spec _

@[simp]
theorem chartUMap_adjointEntry (i j : Fin 3) :
    chartUMap (algebraMap A AU (adjointEntry i j)) =
      totalAlgHom (universalAdjointMatrix i j) := by
  rw [chartUMap_algebraMap, adjointQuotient_adjointEntry]
  rfl

@[simp]
theorem chartUMap_half_adjointEntry_20 :
    chartUMap ((2 : ℚ)⁻¹ • algebraMap A AU (adjointEntry 2 0)) =
      totalAlgHom (UG 1 0 * (UG⁻¹) 0 0) := by
  rw [map_smul, chartUMap_adjointEntry, ← map_smul totalAlgHom,
    half_universalAdjointMatrix_20]

@[simp]
theorem chartUMap_half_adjointEntry_10 :
    chartUMap ((2 : ℚ)⁻¹ • algebraMap A AU (adjointEntry 1 0)) =
      totalAlgHom (UG 0 0 * (UG⁻¹) 0 1) := by
  rw [map_smul, chartUMap_adjointEntry, ← map_smul totalAlgHom,
    half_universalAdjointMatrix_10]

noncomputable def baseUUnit : AUˣ :=
  (IsLocalization.Away.algebraMap_isUnit chartU).unit

@[simp]
theorem baseUUnit_val : (baseUUnit : AU) = algebraMap A AU chartU :=
  IsUnit.unit_spec _

noncomputable def mappedBaseUUnit : BUˣ :=
  Units.map chartUMap.toRingHom baseUUnit

@[simp]
theorem chartUMap_baseUUnit_inv :
    chartUMap (↑(baseUUnit⁻¹) : AU) =
      (↑(mappedBaseUUnit⁻¹) : BU) := rfl

theorem mappedBaseUUnit_val :
    (mappedBaseUUnit : BU) =
      totalAlgHom (UG 0 0 * (UG⁻¹) 0 0) := by
  change chartUMap (baseUUnit : AU) = _
  rw [baseUUnit_val, chartUMap_algebraMap, adjointQuotient_chartU]
  rfl

theorem mappedBaseUUnit_val_expanded :
    (mappedBaseUUnit : BU) =
      algebraMap B BU (UG 0 0) * algebraMap B BU ((UG⁻¹) 0 0) := by
  rw [mappedBaseUUnit_val, map_mul]
  rfl

theorem mappedBaseUUnit_eq_mul :
    mappedBaseUUnit = totalAUnit * totalAlphaUnit := by
  apply Units.ext
  simp [mappedBaseUUnit_val_expanded]

noncomputable def normalizedU : Matrix (Fin 2) (Fin 2) AU :=
  !![1,
      algebraMap A AU (adjointEntry 0 2) * (↑(baseUUnit⁻¹) : AU);
     ((2 : ℚ)⁻¹ • algebraMap A AU (adjointEntry 2 0)) *
        (↑(baseUUnit⁻¹) : AU),
      algebraMap A AU (adjointEntry 2 2) * (↑(baseUUnit⁻¹) : AU)]

noncomputable def normalizedUInv : Matrix (Fin 2) (Fin 2) AU :=
  !![algebraMap A AU chartU,
      (2 : ℚ)⁻¹ • algebraMap A AU (adjointEntry 1 0);
     algebraMap A AU (adjointEntry 0 1),
      algebraMap A AU (adjointEntry 1 1)]

theorem cancel_totalAlphaUnit (x : BU) :
    x * (totalAlphaUnit : BU) *
        ((↑(totalAlphaUnit⁻¹) : BU) * (↑(totalAUnit⁻¹) : BU)) =
      (↑(totalAUnit⁻¹) : BU) * x := by
  calc
    x * (totalAlphaUnit : BU) *
        ((↑(totalAlphaUnit⁻¹) : BU) * (↑(totalAUnit⁻¹) : BU)) =
      x * ((totalAlphaUnit : BU) * (↑(totalAlphaUnit⁻¹) : BU)) *
        (↑(totalAUnit⁻¹) : BU) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]; ring

theorem chartUMap_normalizedU (i j : Fin 2) :
    chartUMap (normalizedU i j) =
      (↑(totalAUnit⁻¹) : BU) * algebraMap B BU (UG i j) := by
  fin_cases i <;> fin_cases j
  · simp [normalizedU]
    calc
      1 = (↑(totalAUnit⁻¹) : BU) * (totalAUnit : BU) :=
        (Units.inv_mul totalAUnit).symm
      _ = _ := by rw [totalAUnit_val]; rfl
  · simp [normalizedU, adjointQuotient_adjointEntry,
      universalAdjointMatrix_02, chartUMap_baseUUnit_inv,
      mappedBaseUUnit_eq_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← totalAlphaUnit_val]
    exact cancel_totalAlphaUnit _
  · simp [normalizedU, chartUMap_baseUUnit_inv,
      mappedBaseUUnit_eq_mul]
    rw [← smul_mul_assoc, adjointQuotient_adjointEntry]
    change ((2 : ℚ)⁻¹ • totalAlgHom (universalAdjointMatrix 2 0)) *
        ((↑(totalAlphaUnit⁻¹) : BU) * (↑(totalAUnit⁻¹) : BU)) = _
    rw [← map_smul totalAlgHom, half_universalAdjointMatrix_20,
      map_mul]
    simp only [totalAlgHom_apply]
    rw [← totalAlphaUnit_val]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact cancel_totalAlphaUnit _
  · simp [normalizedU, adjointQuotient_adjointEntry,
      universalAdjointMatrix_22, chartUMap_baseUUnit_inv,
      mappedBaseUUnit_eq_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← totalAlphaUnit_val]
    exact cancel_totalAlphaUnit _

theorem chartUMap_normalizedUInv (i j : Fin 2) :
    chartUMap (normalizedUInv i j) =
      (totalAUnit : BU) * algebraMap B BU ((UG⁻¹) i j) := by
  fin_cases i <;> fin_cases j
  · simp [normalizedUInv, adjointQuotient_chartU]
  · simp [normalizedUInv, adjointQuotient_adjointEntry]
    change (2 : ℚ)⁻¹ • totalAlgHom (universalAdjointMatrix 1 0) = _
    rw [← map_smul totalAlgHom, half_universalAdjointMatrix_10,
      map_mul]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rfl
  · simp [normalizedUInv, adjointQuotient_adjointEntry,
      universalAdjointMatrix_01]
  · simp [normalizedUInv, adjointQuotient_adjointEntry,
      universalAdjointMatrix_11]

theorem normalizedU_mul_normalizedUInv :
    normalizedU * normalizedUInv = 1 := by
  ext i j
  apply chartUMap_injective
  have hmap_one_entry :
      chartUMap ((1 : Matrix (Fin 2) (Fin 2) AU) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    chartUMap_normalizedU, chartUMap_normalizedUInv]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hentry := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M i j) hmat
  have hentry' := congrArg totalAlgHom hentry
  have hentry'' :
      (∑ x, algebraMap B BU (UG i x) *
          algebraMap B BU ((UG⁻¹) x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        totalAlgHom_apply] using hentry'
  calc
    (∑ x, ((↑(totalAUnit⁻¹) : BU) * algebraMap B BU (UG i x)) *
        ((totalAUnit : BU) * algebraMap B BU ((UG⁻¹) x j))) =
      ∑ x, algebraMap B BU (UG i x) *
        algebraMap B BU ((UG⁻¹) x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((↑(totalAUnit⁻¹) : BU) * algebraMap B BU (UG i x)) *
                ((totalAUnit : BU) * algebraMap B BU ((UG⁻¹) x j)) =
              ((↑(totalAUnit⁻¹) : BU) * (totalAUnit : BU)) *
                (algebraMap B BU (UG i x) *
                  algebraMap B BU ((UG⁻¹) x j)) := by ring
            _ = _ := by rw [Units.inv_mul, one_mul]
    _ = if i = j then 1 else 0 := hentry''

theorem normalizedUInv_mul_normalizedU :
    normalizedUInv * normalizedU = 1 := by
  ext i j
  apply chartUMap_injective
  have hmap_one_entry :
      chartUMap ((1 : Matrix (Fin 2) (Fin 2) AU) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    chartUMap_normalizedU, chartUMap_normalizedUInv]
  have hmat :
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
          Matrix (Fin 2) (Fin 2) C2) *
        (UG : Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG⁻¹ * UG = 1 by simp)
  have hentry := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) C2 => M i j) hmat
  have hentry' := congrArg totalAlgHom hentry
  have hentry'' :
      (∑ x, algebraMap B BU ((UG⁻¹) i x) *
          algebraMap B BU (UG x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        totalAlgHom_apply] using hentry'
  calc
    (∑ x, ((totalAUnit : BU) * algebraMap B BU ((UG⁻¹) i x)) *
        ((↑(totalAUnit⁻¹) : BU) * algebraMap B BU (UG x j))) =
      ∑ x, algebraMap B BU ((UG⁻¹) i x) *
        algebraMap B BU (UG x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((totalAUnit : BU) * algebraMap B BU ((UG⁻¹) i x)) *
                ((↑(totalAUnit⁻¹) : BU) * algebraMap B BU (UG x j)) =
              ((totalAUnit : BU) * (↑(totalAUnit⁻¹) : BU)) *
                (algebraMap B BU ((UG⁻¹) i x) *
                  algebraMap B BU (UG x j)) := by ring
            _ = _ := by rw [Units.mul_inv, one_mul]
    _ = if i = j then 1 else 0 := hentry''

/-- The normalized matrix is an actual `GL₂` point on the `U`-chart. -/
noncomputable def normalizedUUnit :
    Matrix.GeneralLinearGroup (Fin 2) AU :=
  Matrix.GeneralLinearGroup.mk'' normalizedU
    (Matrix.isUnit_det_of_right_inverse normalizedU_mul_normalizedUInv)

@[simp]
theorem normalizedUUnit_apply (i j : Fin 2) :
    normalizedUUnit i j = normalizedU i j := rfl

theorem normalizedUUnit_inv_val :
    (((normalizedUUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AU) :
        Matrix (Fin 2) (Fin 2) AU)) = normalizedUInv := by
  have hinv_mul :
      (((normalizedUUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AU) :
          Matrix (Fin 2) (Fin 2) AU)) * normalizedU = 1 := by
    exact congrArg Units.val
      (show normalizedUUnit⁻¹ * normalizedUUnit = 1 by simp)
  calc
    (((normalizedUUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AU) :
        Matrix (Fin 2) (Fin 2) AU)) =
        (((normalizedUUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AU) :
          Matrix (Fin 2) (Fin 2) AU)) * 1 := by rw [mul_one]
    _ = (((normalizedUUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AU) :
          Matrix (Fin 2) (Fin 2) AU)) *
        (normalizedU * normalizedUInv) := by
          rw [normalizedU_mul_normalizedUInv]
    _ = ((((normalizedUUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) AU) :
          Matrix (Fin 2) (Fin 2) AU)) * normalizedU) *
        normalizedUInv := by rw [Matrix.mul_assoc]
    _ = normalizedUInv := by rw [hinv_mul, one_mul]

@[simp]
theorem normalizedUUnit_inv_apply (i j : Fin 2) :
    normalizedUUnit⁻¹ i j = normalizedUInv i j := by
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) AU => M i j)
    normalizedUUnit_inv_val

local notation "LU" => LaurentPolynomial AU

noncomputable local instance chartUAlgebra : Algebra AU BU :=
  chartUMap.toRingHom.toAlgebra

local instance chartUScalarTower : IsScalarTower ℚ AU BU :=
  IsScalarTower.of_algebraMap_eq fun r => (chartUMap.commutes r).symm

local instance polynomialLaurentScalarTower :
    IsScalarTower AU (Polynomial AU) LU :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change LaurentPolynomial.C r =
      Polynomial.toLaurent (Polynomial.C r)
    rw [Polynomial.toLaurent_C]

/-- Reinsert the scalar coordinate `T` into the normalized matrix. -/
noncomputable def reconstructedUUnit :
    Matrix.GeneralLinearGroup (Fin 2) LU :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (LaurentPowerMap.tUnit AU) *
    Matrix.GeneralLinearGroup.map LaurentPolynomial.C normalizedUUnit

@[simp]
theorem reconstructedUUnit_apply (i j : Fin 2) :
    reconstructedUUnit i j =
      LaurentPolynomial.T 1 * LaurentPolynomial.C (normalizedU i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [reconstructedUUnit, Matrix.mul_apply, Fin.sum_univ_two,
      LaurentPowerMap.tUnit]

@[simp]
theorem reconstructedUUnit_inv_apply (i j : Fin 2) :
    reconstructedUUnit⁻¹ i j =
      LaurentPolynomial.T (-1) * LaurentPolynomial.C (normalizedUInv i j) := by
  have hrecon : reconstructedUUnit⁻¹ =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C (normalizedUUnit⁻¹) *
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          ((LaurentPowerMap.tUnit AU)⁻¹) := by
    rw [reconstructedUUnit, mul_inv_rev]
    rw [← Matrix.GeneralLinearGroup.map_inv]
    rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))
      (LaurentPowerMap.tUnit AU)]
  rw [hrecon, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
      normalizedUUnit_inv_apply]
  all_goals
    simp [Matrix.GeneralLinearGroup.scalar, LaurentPowerMap.tUnit]

/-- Evaluation `T ↦ a` from the Laurent chart model to localized `GL₂`. -/
noncomputable def laurentToBU : LU →ₐ[AU] BU where
  toRingHom := LaurentPolynomial.eval₂ chartUMap.toRingHom totalAUnit
  commutes' r := by
    change LaurentPolynomial.eval₂ chartUMap.toRingHom totalAUnit
        (LaurentPolynomial.C r) = chartUMap r
    exact LaurentPolynomial.eval₂_C chartUMap.toRingHom totalAUnit r

@[simp]
theorem laurentToBU_C (r : AU) :
    laurentToBU (LaurentPolynomial.C r) = chartUMap r := by
  change LaurentPolynomial.eval₂ chartUMap.toRingHom totalAUnit
      (LaurentPolynomial.C r) = chartUMap r
  exact LaurentPolynomial.eval₂_C chartUMap.toRingHom totalAUnit r

@[simp]
theorem laurentToBU_T :
    laurentToBU (LaurentPolynomial.T 1) = (totalAUnit : BU) := by
  change LaurentPolynomial.eval₂ chartUMap.toRingHom totalAUnit
      (LaurentPolynomial.T 1) = (totalAUnit : BU)
  simp

/-- The reconstructed matrix defines a point of represented `GL₂`. -/
noncomputable def reconstructedUPoint : B →ₐ[ℚ] LU :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ reconstructedUUnit

theorem laurentToBU_reconstructedUPoint :
    (laurentToBU.restrictScalars ℚ).comp reconstructedUPoint = totalAlgHom := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, reconstructedUPoint,
    GeneralLinearCoordinate.pointOfMatrix_entry, reconstructedUUnit_apply]
  rw [map_mul]
  change laurentToBU (LaurentPolynomial.T 1) *
      laurentToBU (LaurentPolynomial.C (normalizedU i j)) = _
  simp only [laurentToBU_T, laurentToBU_C]
  rw [chartUMap_normalizedU]
  change (totalAUnit : BU) * ((↑(totalAUnit⁻¹) : BU) *
      algebraMap B BU (UG i j)) = algebraMap B BU (UG i j)
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem reconstructedUPoint_universalInverse (i j : Fin 2) :
    reconstructedUPoint ((UG⁻¹) i j) = reconstructedUUnit⁻¹ i j := by
  have hmap :
      Matrix.GeneralLinearGroup.map reconstructedUPoint.toRingHom UG =
        reconstructedUUnit := by
    apply Matrix.GeneralLinearGroup.ext
    intro r s
    rw [Matrix.GeneralLinearGroup.map_apply,
      GeneralLinearCoordinate.universalMatrixUnit_apply]
    change reconstructedUPoint
        (GeneralLinearCoordinate.entry (Fin 2) ℚ r s) = reconstructedUUnit r s
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
      reconstructedUUnit r s
  calc
    reconstructedUPoint ((UG⁻¹) i j) =
        Matrix.GeneralLinearGroup.map reconstructedUPoint.toRingHom UG⁻¹ i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = (Matrix.GeneralLinearGroup.map reconstructedUPoint.toRingHom UG)⁻¹ i j := by
          rw [Matrix.GeneralLinearGroup.map_inv]
    _ = reconstructedUUnit⁻¹ i j := by rw [hmap]

theorem reconstructedUPoint_chartU :
    reconstructedUPoint (adjointQuotientAlgHom chartU) =
      LaurentPolynomial.C (algebraMap A AU chartU) := by
  change reconstructedUPoint (adjointQuotient chartU) = _
  rw [adjointQuotient_chartU, map_mul]
  rw [show reconstructedUPoint (UG 0 0) = reconstructedUUnit 0 0 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
      reconstructedUUnit 0 0]
  rw [reconstructedUPoint_universalInverse]
  rw [reconstructedUUnit_apply, reconstructedUUnit_inv_apply]
  simp [normalizedU, normalizedUInv]

theorem reconstructedUPoint_chartU_isUnit :
    IsUnit (reconstructedUPoint (adjointQuotientAlgHom chartU)) := by
  rw [reconstructedUPoint_chartU]
  exact IsUnit.map LaurentPolynomial.C
    (IsLocalization.Away.algebraMap_isUnit chartU)

/-- Extend the reconstructed point from `GL₂` to its localized `U`-chart. -/
noncomputable def buToLaurentQ : BU →ₐ[ℚ] LU :=
  IsLocalization.liftAlgHom (M := Submonoid.powers
      (adjointQuotientAlgHom chartU))
    (f := reconstructedUPoint) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact reconstructedUPoint_chartU_isUnit.pow n)

@[simp]
theorem buToLaurentQ_algebraMap (x : B) :
    buToLaurentQ (algebraMap B BU x) = reconstructedUPoint x := by
  exact IsLocalization.lift_eq _ x

theorem laurentToBU_comp_buToLaurentQ :
    (laurentToBU.restrictScalars ℚ).comp buToLaurentQ = AlgHom.id ℚ BU := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (adjointQuotientAlgHom chartU))
  apply AlgHom.ext
  intro x
  change laurentToBU (buToLaurentQ (algebraMap B BU x)) =
    algebraMap B BU x
  rw [buToLaurentQ_algebraMap]
  exact congrArg (fun f : B →ₐ[ℚ] BU => f x)
    laurentToBU_reconstructedUPoint

theorem scalar_conjugate
    {R : Type*} [CommRing R] (u : Rˣ) (X : sl2 R) :
    conjugate (Matrix.GeneralLinearGroup.scalar (Fin 2) u) X = X := by
  apply Subtype.ext
  change Matrix.diagonal (fun _ => (u : R)) * X.1 *
      Matrix.diagonal (fun _ => (↑(u⁻¹) : R)) = X.1
  rw [← Matrix.smul_eq_diagonal_mul]
  rw [← Matrix.smul_eq_mul_diagonal]
  simp [smul_smul]

theorem representation_scalar
    {R : Type*} [CommRing R] (u : Rˣ) :
    representation R (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [representation_apply_eq_coord, scalar_conjugate]
  rw [LinearEquiv.apply_symm_apply]
  classical
  by_cases hij : i = j
  · subst j
    simp [Pi.single]
  · simp [Pi.single, hij]

noncomputable def totalUniversalMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) BU :=
  Matrix.GeneralLinearGroup.map (algebraMap B BU) UG

theorem map_normalizedUUnit :
    Matrix.GeneralLinearGroup.map chartUMap.toRingHom normalizedUUnit =
      Matrix.GeneralLinearGroup.scalar (Fin 2) totalAUnit⁻¹ *
        totalUniversalMatrixUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply, normalizedUUnit_apply]
  change chartUMap (normalizedU i j) = _
  rw [chartUMap_normalizedU]
  fin_cases i <;> fin_cases j <;>
    simp [totalUniversalMatrixUnit, Matrix.GeneralLinearGroup.scalar,
      Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def adjointImageMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 3) A :=
  GeneralLinearCoordinate.matrixUnitOfPoint (Fin 3) ℚ
    (AlgHomClass.toAlgHom adjointImageInclusion)

@[simp]
theorem adjointImageMatrixUnit_apply (i j : Fin 3) :
    adjointImageMatrixUnit i j = adjointEntry i j := by
  rw [adjointImageMatrixUnit,
    GeneralLinearCoordinate.matrixUnitOfPoint_apply]
  rfl

noncomputable def localizedAdjointMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 3) AU :=
  Matrix.GeneralLinearGroup.map (algebraMap A AU) adjointImageMatrixUnit

@[simp]
theorem localizedAdjointMatrixUnit_apply (i j : Fin 3) :
    localizedAdjointMatrixUnit i j =
      algebraMap A AU (adjointEntry i j) := by
  rw [localizedAdjointMatrixUnit, Matrix.GeneralLinearGroup.map_apply,
    adjointImageMatrixUnit_apply]

theorem normalizedUUnit_representation :
    representation AU normalizedUUnit = localizedAdjointMatrixUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply chartUMap_injective
  calc
    chartUMap (representation AU normalizedUUnit i j) =
        Matrix.GeneralLinearGroup.map chartUMap.toRingHom
          (representation AU normalizedUUnit) i j := by
            rw [Matrix.GeneralLinearGroup.map_apply]
            rfl
    _ = representation BU
          (Matrix.GeneralLinearGroup.map chartUMap.toRingHom normalizedUUnit) i j := by
            rw [representation_map]
    _ = representation BU
          (Matrix.GeneralLinearGroup.scalar (Fin 2) totalAUnit⁻¹ *
            totalUniversalMatrixUnit) i j := by rw [map_normalizedUUnit]
    _ = (representation BU
          (Matrix.GeneralLinearGroup.scalar (Fin 2) totalAUnit⁻¹) *
            representation BU totalUniversalMatrixUnit) i j := by
              rw [map_mul]
    _ = representation BU totalUniversalMatrixUnit i j := by
          rw [representation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map (algebraMap B BU)
          universalAdjointMatrix i j := by
            rw [totalUniversalMatrixUnit, representation_map]
            rfl
    _ = totalAlgHom (universalAdjointMatrix i j) := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = chartUMap (algebraMap A AU (adjointEntry i j)) := by
          rw [chartUMap_adjointEntry]
    _ = chartUMap (localizedAdjointMatrixUnit i j) := by
          rw [localizedAdjointMatrixUnit_apply]

theorem reconstructedUUnit_representation :
    representation LU reconstructedUUnit =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C
        localizedAdjointMatrixUnit := by
  calc
    representation LU reconstructedUUnit =
        representation LU
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (LaurentPowerMap.tUnit AU) *
            Matrix.GeneralLinearGroup.map LaurentPolynomial.C
              normalizedUUnit) := rfl
    _ = representation LU
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (LaurentPowerMap.tUnit AU)) *
        representation LU
          (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            normalizedUUnit) := by rw [map_mul]
    _ = representation LU
          (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            normalizedUUnit) := by rw [representation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map LaurentPolynomial.C
          (representation AU normalizedUUnit) := by rw [representation_map]
    _ = _ := by rw [normalizedUUnit_representation]

theorem reconstructedUPoint_universalMatrixUnit :
    Matrix.GeneralLinearGroup.map reconstructedUPoint.toRingHom UG =
      reconstructedUUnit := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change reconstructedUPoint
      (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = reconstructedUUnit i j
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
    reconstructedUUnit i j

theorem reconstructedUPoint_universalAdjointMatrix (i j : Fin 3) :
    reconstructedUPoint (universalAdjointMatrix i j) =
      representation LU reconstructedUUnit i j := by
  calc
    reconstructedUPoint (universalAdjointMatrix i j) =
        Matrix.GeneralLinearGroup.map reconstructedUPoint.toRingHom
          universalAdjointMatrix i j := by
            rw [Matrix.GeneralLinearGroup.map_apply]
            rfl
    _ = representation LU
          (Matrix.GeneralLinearGroup.map reconstructedUPoint.toRingHom UG) i j := by
            rw [representation_map]
            rfl
    _ = _ := by rw [reconstructedUPoint_universalMatrixUnit]

noncomputable def reconstructedAdjointAlgHom : A →ₐ[ℚ] LU :=
  reconstructedUPoint.comp adjointQuotientAlgHom

noncomputable def localizedCoefficientAlgHom : A →ₐ[ℚ] LU :=
  (IsScalarTower.toAlgHom ℚ AU LU).comp
    (IsScalarTower.toAlgHom ℚ A AU)

theorem reconstructedAdjointAlgHom_eq_localizedCoefficient :
    reconstructedAdjointAlgHom = localizedCoefficientAlgHom := by
  have hcomp :
      reconstructedAdjointAlgHom.comp
          (AlgHomClass.toAlgHom adjointImageInclusion) =
        localizedCoefficientAlgHom.comp
          (AlgHomClass.toAlgHom adjointImageInclusion) := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    change reconstructedUPoint
        (adjointQuotient (adjointImageInclusion
          (GeneralLinearCoordinate.entry (Fin 3) ℚ i j))) =
      LaurentPolynomial.C (algebraMap A AU
        (adjointImageInclusion
          (GeneralLinearCoordinate.entry (Fin 3) ℚ i j)))
    change reconstructedUPoint (adjointQuotient (adjointEntry i j)) =
      LaurentPolynomial.C (algebraMap A AU (adjointEntry i j))
    rw [adjointQuotient_adjointEntry,
      reconstructedUPoint_universalAdjointMatrix,
      reconstructedUUnit_representation,
      Matrix.GeneralLinearGroup.map_apply,
      localizedAdjointMatrixUnit_apply]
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
    (fun f : GeneralLinearCoordinate.Coordinate (Fin 3) ℚ →ₐ[ℚ] LU => f y)
    hcomp

theorem buToLaurentQ_chartUMap_algebraMap (x : A) :
    buToLaurentQ (chartUMap (algebraMap A AU x)) =
      LaurentPolynomial.C (algebraMap A AU x) := by
  rw [chartUMap_algebraMap, buToLaurentQ_algebraMap]
  exact congrArg (fun f : A →ₐ[ℚ] LU => f x)
    reconstructedAdjointAlgHom_eq_localizedCoefficient

theorem buToLaurentQ_comp_chartUMap :
    buToLaurentQ.comp chartUMap = IsScalarTower.toAlgHom ℚ AU LU := by
  apply IsLocalization.algHom_ext (Submonoid.powers chartU)
  apply AlgHom.ext
  intro x
  change buToLaurentQ (chartUMap (algebraMap A AU x)) =
    LaurentPolynomial.C (algebraMap A AU x)
  exact buToLaurentQ_chartUMap_algebraMap x

/-- The inverse chart map, now with its genuine `AU`-algebra structure. -/
noncomputable def buToLaurent : BU →ₐ[AU] LU where
  toRingHom := buToLaurentQ.toRingHom
  commutes' r := by
    change buToLaurentQ (chartUMap r) = LaurentPolynomial.C r
    exact congrArg (fun f : AU →ₐ[ℚ] LU => f r)
      buToLaurentQ_comp_chartUMap

@[simp]
theorem buToLaurent_algebraMap (x : B) :
    buToLaurent (algebraMap B BU x) = reconstructedUPoint x :=
  buToLaurentQ_algebraMap x

theorem buToLaurent_totalAUnit :
    buToLaurent (totalAUnit : BU) = LaurentPolynomial.T 1 := by
  rw [totalAUnit_val, buToLaurent_algebraMap]
  rw [show reconstructedUPoint (UG 0 0) = reconstructedUUnit 0 0 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℚ
      reconstructedUUnit 0 0]
  rw [reconstructedUUnit_apply]
  simp [normalizedU]

theorem buToLaurent_comp_laurentToBU :
    buToLaurent.comp laurentToBU = AlgHom.id AU LU := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (Polynomial.X : Polynomial AU))
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply]
  have hX :
      (Algebra.algHom AU (Polynomial AU) LU) Polynomial.X =
        LaurentPolynomial.T 1 := by
    change algebraMap (Polynomial AU) LU Polynomial.X =
      LaurentPolynomial.T 1
    rw [LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
  rw [hX]
  change buToLaurent (laurentToBU (LaurentPolynomial.T 1)) =
    LaurentPolynomial.T 1
  rw [laurentToBU_T, buToLaurent_totalAUnit]

theorem laurentToBU_comp_buToLaurent :
    laurentToBU.comp buToLaurent = AlgHom.id AU BU := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : BU →ₐ[ℚ] BU => f x)
    laurentToBU_comp_buToLaurentQ

/-- The first principal chart of `GL₂ → PGL₂` is a Laurent extension. -/
noncomputable def chartUAlgEquiv : LU ≃ₐ[AU] BU where
  toFun := laurentToBU
  invFun := buToLaurent
  left_inv x := congrArg (fun f : LU →ₐ[AU] LU => f x)
    buToLaurent_comp_laurentToBU
  right_inv x := congrArg (fun f : BU →ₐ[AU] BU => f x)
    laurentToBU_comp_buToLaurent
  map_mul' := map_mul laurentToBU
  map_add' := map_add laurentToBU
  map_smul' := map_smul laurentToBU

theorem chartU_faithfullyFlat : Module.FaithfullyFlat AU BU := by
  -- Mathlib v4.34: Laurent polynomials are a structure, so go through the coefficient equivalence.
  haveI : Module.FaithfullyFlat AU (ℤ →₀ AU) :=
    Module.FaithfullyFlat.finsupp (R := AU) ℤ
  letI : Module.FaithfullyFlat AU LU :=
    Module.FaithfullyFlat.of_linearEquiv AU (ℤ →₀ AU)
      (AddMonoidAlgebra.coeffLinearEquiv AU (S := AU) (M := ℤ))
  exact Module.FaithfullyFlat.of_linearEquiv AU LU
    chartUAlgEquiv.symm.toLinearEquiv

noncomputable local instance adjointQuotientAlgebra : Algebra A B :=
  adjointQuotientAlgHom.toRingHom.toAlgebra

local instance adjointQuotientScalarTower : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun r => (adjointQuotientAlgHom.commutes r).symm

local notation "TBU" => AU ⊗[A] B

noncomputable local instance tensorURightAlgebra : Algebra B TBU :=
  Algebra.TensorProduct.rightAlgebra

noncomputable def tensorUToBUAlgEquiv : TBU ≃ₐ[B] BU :=
  IsLocalization.Away.tensorRightEquiv B chartU AU

theorem tensorUToBUAlgEquiv_algebraMap_AU (r : AU) :
    tensorUToBUAlgEquiv (algebraMap AU TBU r) = chartUMap r := by
  let f : AU →+* BU :=
    tensorUToBUAlgEquiv.toRingEquiv.toRingHom.comp (algebraMap AU TBU)
  have hf : f = chartUMap.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers chartU)
    ext x
    change tensorUToBUAlgEquiv
        (algebraMap AU TBU (algebraMap A AU x)) =
      chartUMap (algebraMap A AU x)
    calc
      tensorUToBUAlgEquiv
          (algebraMap AU TBU (algebraMap A AU x)) =
          tensorUToBUAlgEquiv
            (algebraMap B TBU (adjointQuotientAlgHom x)) := by
            congr 1
            change (algebraMap A AU x) ⊗ₜ[A] (1 : B) =
              (1 : AU) ⊗ₜ[A] algebraMap A B x
            rw [Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      _ = algebraMap B BU (adjointQuotientAlgHom x) :=
        tensorUToBUAlgEquiv.commutes _
      _ = chartUMap (algebraMap A AU x) :=
        (chartUMap_algebraMap x).symm
  exact congrArg (fun h : AU →+* BU => h r) hf

noncomputable def tensorUToBULinearEquiv : TBU ≃ₗ[AU] BU where
  toFun := tensorUToBUAlgEquiv
  invFun := tensorUToBUAlgEquiv.symm
  left_inv := tensorUToBUAlgEquiv.left_inv
  right_inv := tensorUToBUAlgEquiv.right_inv
  map_add' := map_add tensorUToBUAlgEquiv
  map_smul' r x := by
    rw [RingHom.id_apply]
    change tensorUToBUAlgEquiv (r • x) =
      r • tensorUToBUAlgEquiv x
    rw [show r • x = algebraMap AU TBU r * x by
      exact Algebra.smul_def r x]
    rw [show r • tensorUToBUAlgEquiv x =
        algebraMap AU BU r * tensorUToBUAlgEquiv x by
      exact Algebra.smul_def r (tensorUToBUAlgEquiv x)]
    rw [map_mul, tensorUToBUAlgEquiv_algebraMap_AU]
    rfl

theorem chartU_baseChange_faithfullyFlat :
    Module.FaithfullyFlat AU TBU := by
  letI : Module.FaithfullyFlat AU BU := chartU_faithfullyFlat
  exact Module.FaithfullyFlat.of_linearEquiv AU BU
    tensorUToBULinearEquiv

end GL2Adjoint
end VasiuICM
