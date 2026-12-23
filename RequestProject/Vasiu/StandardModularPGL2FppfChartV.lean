import RequestProject.Vasiu.StandardModularPGL2FppfChartU

/-!
# The second integral chart of GL2 to PGL2

These coordinate identities are the signed integral normalization formulas
needed to reconstruct the second principal Laurent chart of the exact
represented adjoint quotient over `IntLocalizedAt p hp`.
-/

namespace VasiuICM
namespace GL2AdjointIntegralModel

open GL2AdjointBase
open scoped TensorProduct

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp
local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) O
local notation "UG" =>
  GeneralLinearCoordinate.universalMatrixUnit (Fin 2) O

noncomputable local instance integralGL2HopfV : HopfAlgebra O C2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) O

noncomputable local instance integralGL3HopfV : HopfAlgebra O
    (GeneralLinearCoordinate.Coordinate (Fin 3) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) O

theorem universalAdjointMatrix_12 :
    universalAdjointMatrix O 1 2 = UG 0 1 * (UG⁻¹) 0 1 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 2 1))).1 0 1 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 2 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 1) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_21 :
    universalAdjointMatrix O 2 1 = UG 1 0 * (UG⁻¹) 1 0 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 1 1))).1 1 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 1 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 1 0) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single]

theorem half_universalAdjointMatrix_20_eq_neg
    (five_le_p : 5 ≤ p) :
    half p hp five_le_p • universalAdjointMatrix O 2 0 =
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

theorem neg_half_universalAdjointMatrix_10
    (five_le_p : 5 ≤ p) :
    -(half p hp five_le_p • universalAdjointMatrix O 1 0) =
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

section IntegralChartV

variable (five_le_p : 5 ≤ p)

local notation "A" => IntegralAdjointCoord p hp
local notation "B" => C2
local notation "AV" => Localization.Away (integralChartV p hp five_le_p)

noncomputable def integralChartVMap : AV →ₐ[O]
    Localization.Away
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p)) :=
  Localization.awayMapₐ (integralAdjointQuotientAlgHom p hp)
    (integralChartV p hp five_le_p)

local notation "BV" =>
  Localization.Away
    (integralAdjointQuotientAlgHom p hp
      (integralChartV p hp five_le_p))

noncomputable def integralTotalVAlgHom : B →ₐ[O] BV :=
  IsScalarTower.toAlgHom O B BV

@[simp]
theorem integralTotalVAlgHom_apply (x : B) :
    integralTotalVAlgHom p hp five_le_p x = algebraMap B BV x := rfl

theorem integralChartVMap_injective :
    Function.Injective (integralChartVMap p hp five_le_p) := by
  apply IsLocalization.Away.mapₐ_injective_of_injective
  exact Ideal.kerLiftAlg_injective
    (adjointBialgHom O :
      GeneralLinearCoordinate.Coordinate (Fin 3) O →ₐ[O] B)

@[simp]
theorem integralChartVMap_algebraMap (x : A) :
    integralChartVMap p hp five_le_p (algebraMap A AV x) =
      algebraMap B BV (integralAdjointQuotient p hp x) := by
  unfold integralChartVMap Localization.awayMapₐ
    IsLocalization.Away.mapₐ
  exact IsLocalization.map_eq
    (R := A) (S := AV) (P := B) (Q := BV)
    (M := Submonoid.powers (integralChartV p hp five_le_p))
    (T := Submonoid.powers
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p)))
    (g := (integralAdjointQuotientAlgHom p hp).toRingHom)
    (by
      rintro y ⟨n, rfl⟩
      exact ⟨n, by simp⟩) x

theorem integralTotal_chartV_isUnit :
    IsUnit (algebraMap B BV
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p))) :=
  IsLocalization.Away.algebraMap_isUnit
    (integralAdjointQuotientAlgHom p hp
      (integralChartV p hp five_le_p))

theorem integralTotal_b_isUnit :
    IsUnit (algebraMap B BV (UG 0 1)) := by
  have hv := integralTotal_chartV_isUnit p hp five_le_p
  change IsUnit (algebraMap B BV
    (integralAdjointQuotient p hp
      (integralChartV p hp five_le_p))) at hv
  rw [integralAdjointQuotient_integralChartV, map_neg,
    IsUnit.neg_iff, map_mul] at hv
  exact (IsUnit.mul_iff.mp hv).1

theorem integralTotal_gamma_isUnit :
    IsUnit (algebraMap B BV ((UG⁻¹) 1 0)) := by
  have hv := integralTotal_chartV_isUnit p hp five_le_p
  change IsUnit (algebraMap B BV
    (integralAdjointQuotient p hp
      (integralChartV p hp five_le_p))) at hv
  rw [integralAdjointQuotient_integralChartV, map_neg,
    IsUnit.neg_iff, map_mul] at hv
  exact (IsUnit.mul_iff.mp hv).2

noncomputable def integralTotalBUnit : BVˣ :=
  (integralTotal_b_isUnit p hp five_le_p).unit

noncomputable def integralTotalGammaUnit : BVˣ :=
  (integralTotal_gamma_isUnit p hp five_le_p).unit

@[simp]
theorem integralTotalBUnit_val :
    (integralTotalBUnit p hp five_le_p : BV) =
      algebraMap B BV (UG 0 1) := IsUnit.unit_spec _

@[simp]
theorem integralTotalGammaUnit_val :
    (integralTotalGammaUnit p hp five_le_p : BV) =
      algebraMap B BV ((UG⁻¹) 1 0) := IsUnit.unit_spec _

@[simp]
theorem integralChartVMap_adjointEntry (i j : Fin 3) :
    integralChartVMap p hp five_le_p
        (algebraMap A AV (integralAdjointEntry p hp i j)) =
      integralTotalVAlgHom p hp five_le_p
        (universalAdjointMatrix O i j) := by
  rw [integralChartVMap_algebraMap,
    integralAdjointQuotient_integralAdjointEntry]
  rfl

noncomputable def integralBaseVUnit : AVˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (integralChartV p hp five_le_p)).unit

@[simp]
theorem integralBaseVUnit_val :
    (integralBaseVUnit p hp five_le_p : AV) =
      algebraMap A AV (integralChartV p hp five_le_p) := IsUnit.unit_spec _

noncomputable def integralMappedBaseVUnit : BVˣ :=
  Units.map (integralChartVMap p hp five_le_p).toRingHom
    (integralBaseVUnit p hp five_le_p)

@[simp]
theorem integralChartVMap_baseVUnit_inv :
    integralChartVMap p hp five_le_p
        (↑((integralBaseVUnit p hp five_le_p)⁻¹) : AV) =
      (↑((integralMappedBaseVUnit p hp five_le_p)⁻¹) : BV) := rfl

theorem integralMappedBaseVUnit_val :
    (integralMappedBaseVUnit p hp five_le_p : BV) =
      integralTotalVAlgHom p hp five_le_p
        (-(UG 0 1 * (UG⁻¹) 1 0)) := by
  change integralChartVMap p hp five_le_p
      (integralBaseVUnit p hp five_le_p : AV) = _
  rw [integralBaseVUnit_val, integralChartVMap_algebraMap,
    integralAdjointQuotient_integralChartV]
  rfl

theorem integralMappedBaseVUnit_val_expanded :
    (integralMappedBaseVUnit p hp five_le_p : BV) =
      -(algebraMap B BV (UG 0 1) *
        algebraMap B BV ((UG⁻¹) 1 0)) := by
  rw [integralMappedBaseVUnit_val, map_neg, map_mul]
  rfl

theorem integralMappedBaseVUnit_eq_neg_mul :
    integralMappedBaseVUnit p hp five_le_p =
      -(integralTotalBUnit p hp five_le_p *
        integralTotalGammaUnit p hp five_le_p) := by
  apply Units.ext
  simp [integralMappedBaseVUnit_val_expanded]

noncomputable def integralNormalizedV : Matrix (Fin 2) (Fin 2) AV :=
  !![-(algebraMap A AV (integralAdjointEntry p hp 0 1) *
        (↑((integralBaseVUnit p hp five_le_p)⁻¹) : AV)),
      1;
     -(algebraMap A AV (integralAdjointEntry p hp 2 1) *
        (↑((integralBaseVUnit p hp five_le_p)⁻¹) : AV)),
      (half p hp five_le_p •
        algebraMap A AV (integralAdjointEntry p hp 2 0)) *
        (↑((integralBaseVUnit p hp five_le_p)⁻¹) : AV)]

noncomputable def integralNormalizedVInv : Matrix (Fin 2) (Fin 2) AV :=
  !![algebraMap A AV (integralAdjointEntry p hp 0 2),
      algebraMap A AV (integralAdjointEntry p hp 1 2);
     -algebraMap A AV (integralChartV p hp five_le_p),
      -(half p hp five_le_p •
        algebraMap A AV (integralAdjointEntry p hp 1 0))]

theorem integralCancel_totalGammaUnit (x : BV) :
    x * (integralTotalGammaUnit p hp five_le_p : BV) *
        ((↑((integralTotalGammaUnit p hp five_le_p)⁻¹) : BV) *
          (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV)) =
      (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) * x := by
  calc
    x * (integralTotalGammaUnit p hp five_le_p : BV) *
        ((↑((integralTotalGammaUnit p hp five_le_p)⁻¹) : BV) *
          (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV)) =
      x * ((integralTotalGammaUnit p hp five_le_p : BV) *
          (↑((integralTotalGammaUnit p hp five_le_p)⁻¹) : BV)) *
        (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]; ring

theorem integralChartVMap_normalizedV (i j : Fin 2) :
    integralChartVMap p hp five_le_p
        (integralNormalizedV p hp five_le_p i j) =
      (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
        algebraMap B BV (UG i j) := by
  fin_cases i <;> fin_cases j
  · simp [integralNormalizedV,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_01, integralChartVMap_baseVUnit_inv,
      integralMappedBaseVUnit_eq_neg_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← integralTotalGammaUnit_val]
    exact integralCancel_totalGammaUnit p hp five_le_p _
  · simp [integralNormalizedV]
    calc
      1 = (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
          (integralTotalBUnit p hp five_le_p : BV) :=
        (Units.inv_mul _).symm
      _ = _ := by rw [integralTotalBUnit_val]; rfl
  · simp [integralNormalizedV,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_21, integralChartVMap_baseVUnit_inv,
      integralMappedBaseVUnit_eq_neg_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← integralTotalGammaUnit_val]
    exact integralCancel_totalGammaUnit p hp five_le_p _
  · simp [integralNormalizedV,
      integralChartVMap_baseVUnit_inv,
      integralMappedBaseVUnit_eq_neg_mul]
    rw [← smul_mul_assoc]
    change -((half p hp five_le_p •
      integralTotalVAlgHom p hp five_le_p
        (universalAdjointMatrix O 2 0)) *
        ((↑((integralTotalGammaUnit p hp five_le_p)⁻¹) : BV) *
          (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV))) = _
    rw [← map_smul (integralTotalVAlgHom p hp five_le_p),
      half_universalAdjointMatrix_20_eq_neg, map_neg, map_mul]
    simp only [integralTotalVAlgHom_apply]
    rw [← integralTotalGammaUnit_val]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    simp only [neg_mul, neg_neg]
    exact integralCancel_totalGammaUnit p hp five_le_p _

theorem integralChartVMap_normalizedVInv (i j : Fin 2) :
    integralChartVMap p hp five_le_p
        (integralNormalizedVInv p hp five_le_p i j) =
      (integralTotalBUnit p hp five_le_p : BV) *
        algebraMap B BV ((UG⁻¹) i j) := by
  fin_cases i <;> fin_cases j
  · simp [integralNormalizedVInv,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_02]
  · simp [integralNormalizedVInv,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_12]
  · simp [integralNormalizedVInv,
      integralAdjointQuotient_integralChartV]
  · simp [integralNormalizedVInv,
      integralAdjointQuotient_integralAdjointEntry]
    change -(half p hp five_le_p •
      integralTotalVAlgHom p hp five_le_p
        (universalAdjointMatrix O 1 0)) = _
    rw [← map_smul (integralTotalVAlgHom p hp five_le_p),
      ← map_neg, neg_half_universalAdjointMatrix_10, map_mul]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rfl

theorem integralNormalizedV_mul_integralNormalizedVInv :
    integralNormalizedV p hp five_le_p *
      integralNormalizedVInv p hp five_le_p = 1 := by
  ext i j
  apply integralChartVMap_injective p hp five_le_p
  have hmap_one_entry :
      integralChartVMap p hp five_le_p
          ((1 : Matrix (Fin 2) (Fin 2) AV) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    integralChartVMap_normalizedV,
    integralChartVMap_normalizedVInv]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) B) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) :
            Matrix (Fin 2) (Fin 2) B) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j) hmat
  have hentry' := congrArg
    (integralTotalVAlgHom p hp five_le_p) hentry
  have hentry'' :
      (∑ x, algebraMap B BV (UG i x) *
          algebraMap B BV ((UG⁻¹) x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        integralTotalVAlgHom_apply] using hentry'
  calc
    (∑ x, ((↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
          algebraMap B BV (UG i x)) *
        ((integralTotalBUnit p hp five_le_p : BV) *
          algebraMap B BV ((UG⁻¹) x j))) =
      ∑ x, algebraMap B BV (UG i x) *
        algebraMap B BV ((UG⁻¹) x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
                algebraMap B BV (UG i x)) *
                ((integralTotalBUnit p hp five_le_p : BV) *
                  algebraMap B BV ((UG⁻¹) x j)) =
              ((↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
                (integralTotalBUnit p hp five_le_p : BV)) *
                (algebraMap B BV (UG i x) *
                  algebraMap B BV ((UG⁻¹) x j)) := by ring
            _ = _ := by rw [Units.inv_mul, one_mul]
    _ = if i = j then 1 else 0 := hentry''

theorem integralNormalizedVInv_mul_integralNormalizedV :
    integralNormalizedVInv p hp five_le_p *
      integralNormalizedV p hp five_le_p = 1 := by
  ext i j
  apply integralChartVMap_injective p hp five_le_p
  have hmap_one_entry :
      integralChartVMap p hp five_le_p
          ((1 : Matrix (Fin 2) (Fin 2) AV) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    integralChartVMap_normalizedV,
    integralChartVMap_normalizedVInv]
  have hmat :
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) :
          Matrix (Fin 2) (Fin 2) B) *
        (UG : Matrix (Fin 2) (Fin 2) B) = 1 := by
    exact congrArg Units.val (show UG⁻¹ * UG = 1 by simp)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j) hmat
  have hentry' := congrArg
    (integralTotalVAlgHom p hp five_le_p) hentry
  have hentry'' :
      (∑ x, algebraMap B BV ((UG⁻¹) i x) *
          algebraMap B BV (UG x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        integralTotalVAlgHom_apply] using hentry'
  calc
    (∑ x, ((integralTotalBUnit p hp five_le_p : BV) *
          algebraMap B BV ((UG⁻¹) i x)) *
        ((↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
          algebraMap B BV (UG x j))) =
      ∑ x, algebraMap B BV ((UG⁻¹) i x) *
        algebraMap B BV (UG x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((integralTotalBUnit p hp five_le_p : BV) *
                algebraMap B BV ((UG⁻¹) i x)) *
                ((↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
                  algebraMap B BV (UG x j)) =
              ((integralTotalBUnit p hp five_le_p : BV) *
                (↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV)) *
                (algebraMap B BV ((UG⁻¹) i x) *
                  algebraMap B BV (UG x j)) := by ring
            _ = _ := by rw [Units.mul_inv, one_mul]
    _ = if i = j then 1 else 0 := hentry''

/-- The normalized matrix is an actual integral `GL₂` point on the
second principal chart. -/
noncomputable def integralNormalizedVUnit :
    Matrix.GeneralLinearGroup (Fin 2) AV :=
  Matrix.GeneralLinearGroup.mk'' (integralNormalizedV p hp five_le_p)
    (Matrix.isUnit_det_of_right_inverse
      (integralNormalizedV_mul_integralNormalizedVInv p hp five_le_p))

@[simp]
theorem integralNormalizedVUnit_apply (i j : Fin 2) :
    integralNormalizedVUnit p hp five_le_p i j =
      integralNormalizedV p hp five_le_p i j := rfl

theorem integralNormalizedVUnit_inv_val :
    (((integralNormalizedVUnit p hp five_le_p)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) AV) :
      Matrix (Fin 2) (Fin 2) AV) =
        integralNormalizedVInv p hp five_le_p := by
  have hinv_mul :
      (((integralNormalizedVUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AV) :
        Matrix (Fin 2) (Fin 2) AV) *
          integralNormalizedV p hp five_le_p = 1 := by
    exact congrArg Units.val
      (show (integralNormalizedVUnit p hp five_le_p)⁻¹ *
        integralNormalizedVUnit p hp five_le_p = 1 by simp)
  calc
    (((integralNormalizedVUnit p hp five_le_p)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) AV) :
      Matrix (Fin 2) (Fin 2) AV) =
        (((integralNormalizedVUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AV) :
        Matrix (Fin 2) (Fin 2) AV) * 1 := by rw [mul_one]
    _ = (((integralNormalizedVUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AV) :
        Matrix (Fin 2) (Fin 2) AV) *
          (integralNormalizedV p hp five_le_p *
            integralNormalizedVInv p hp five_le_p) := by
          rw [integralNormalizedV_mul_integralNormalizedVInv]
    _ = ((((integralNormalizedVUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AV) :
        Matrix (Fin 2) (Fin 2) AV) *
          integralNormalizedV p hp five_le_p) *
            integralNormalizedVInv p hp five_le_p := by
          rw [Matrix.mul_assoc]
    _ = integralNormalizedVInv p hp five_le_p := by
          rw [hinv_mul, one_mul]

@[simp]
theorem integralNormalizedVUnit_inv_apply (i j : Fin 2) :
    (integralNormalizedVUnit p hp five_le_p)⁻¹ i j =
      integralNormalizedVInv p hp five_le_p i j := by
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) AV => M i j)
    (integralNormalizedVUnit_inv_val p hp five_le_p)

local notation "LV" => LaurentPolynomial AV

noncomputable local instance integralChartVAlgebraProbe : Algebra AV BV :=
  (integralChartVMap p hp five_le_p).toRingHom.toAlgebra

local instance integralChartVScalarTowerProbe : IsScalarTower O AV BV :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((integralChartVMap p hp five_le_p).commutes r).symm

local instance integralPolynomialLaurentVScalarTowerProbe :
    IsScalarTower AV (Polynomial AV) LV :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change LaurentPolynomial.C r = Polynomial.toLaurent (Polynomial.C r)
    rw [Polynomial.toLaurent_C]

noncomputable def integralReconstructedVUnit :
    Matrix.GeneralLinearGroup (Fin 2) LV :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (LaurentPowerMap.tUnit AV) *
    Matrix.GeneralLinearGroup.map LaurentPolynomial.C
      (integralNormalizedVUnit p hp five_le_p)

@[simp]
theorem integralReconstructedVUnit_apply (i j : Fin 2) :
    integralReconstructedVUnit p hp five_le_p i j =
      LaurentPolynomial.T 1 *
        LaurentPolynomial.C (integralNormalizedV p hp five_le_p i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [integralReconstructedVUnit, Matrix.mul_apply,
      Fin.sum_univ_two, LaurentPowerMap.tUnit]

@[simp]
theorem integralReconstructedVUnit_inv_apply (i j : Fin 2) :
    (integralReconstructedVUnit p hp five_le_p)⁻¹ i j =
      LaurentPolynomial.T (-1) *
        LaurentPolynomial.C
          (integralNormalizedVInv p hp five_le_p i j) := by
  have hrecon : (integralReconstructedVUnit p hp five_le_p)⁻¹ =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C
          ((integralNormalizedVUnit p hp five_le_p)⁻¹) *
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          ((LaurentPowerMap.tUnit AV)⁻¹) := by
    rw [integralReconstructedVUnit, mul_inv_rev]
    rw [← Matrix.GeneralLinearGroup.map_inv]
    rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))
      (LaurentPowerMap.tUnit AV)]
  rw [hrecon, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
      integralNormalizedVUnit_inv_apply]
  all_goals
    simp [Matrix.GeneralLinearGroup.scalar, LaurentPowerMap.tUnit]

noncomputable def integralLaurentToBV : LV →ₐ[AV] BV where
  toRingHom := LaurentPolynomial.eval₂
    (integralChartVMap p hp five_le_p).toRingHom
    (integralTotalBUnit p hp five_le_p)
  commutes' r := by
    change LaurentPolynomial.eval₂
        (integralChartVMap p hp five_le_p).toRingHom
        (integralTotalBUnit p hp five_le_p)
        (LaurentPolynomial.C r) =
      integralChartVMap p hp five_le_p r
    exact LaurentPolynomial.eval₂_C
      (integralChartVMap p hp five_le_p).toRingHom
      (integralTotalBUnit p hp five_le_p) r

@[simp]
theorem integralLaurentToBV_C (r : AV) :
    integralLaurentToBV p hp five_le_p (LaurentPolynomial.C r) =
      integralChartVMap p hp five_le_p r := by
  change LaurentPolynomial.eval₂
      (integralChartVMap p hp five_le_p).toRingHom
      (integralTotalBUnit p hp five_le_p)
      (LaurentPolynomial.C r) =
    integralChartVMap p hp five_le_p r
  exact LaurentPolynomial.eval₂_C
    (integralChartVMap p hp five_le_p).toRingHom
    (integralTotalBUnit p hp five_le_p) r

@[simp]
theorem integralLaurentToBV_T :
    integralLaurentToBV p hp five_le_p (LaurentPolynomial.T 1) =
      (integralTotalBUnit p hp five_le_p : BV) := by
  change LaurentPolynomial.eval₂
      (integralChartVMap p hp five_le_p).toRingHom
      (integralTotalBUnit p hp five_le_p)
      (LaurentPolynomial.T 1) =
    (integralTotalBUnit p hp five_le_p : BV)
  simp

noncomputable def integralReconstructedVPoint : B →ₐ[O] LV :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) O
    (integralReconstructedVUnit p hp five_le_p)

theorem integralLaurentToBV_reconstructedVPoint :
    ((integralLaurentToBV p hp five_le_p).restrictScalars O).comp
        (integralReconstructedVPoint p hp five_le_p) =
      integralTotalVAlgHom p hp five_le_p := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, integralReconstructedVPoint,
    GeneralLinearCoordinate.pointOfMatrix_entry,
    integralReconstructedVUnit_apply]
  rw [map_mul]
  change integralLaurentToBV p hp five_le_p (LaurentPolynomial.T 1) *
      integralLaurentToBV p hp five_le_p
        (LaurentPolynomial.C
          (integralNormalizedV p hp five_le_p i j)) = _
  simp only [integralLaurentToBV_T, integralLaurentToBV_C]
  rw [integralChartVMap_normalizedV]
  change (integralTotalBUnit p hp five_le_p : BV) *
      ((↑((integralTotalBUnit p hp five_le_p)⁻¹) : BV) *
        algebraMap B BV (UG i j)) = algebraMap B BV (UG i j)
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem integralReconstructedVPoint_universalInverse (i j : Fin 2) :
    integralReconstructedVPoint p hp five_le_p ((UG⁻¹) i j) =
      (integralReconstructedVUnit p hp five_le_p)⁻¹ i j := by
  have hmap :
      Matrix.GeneralLinearGroup.map
          (integralReconstructedVPoint p hp five_le_p).toRingHom UG =
        integralReconstructedVUnit p hp five_le_p := by
    apply Matrix.GeneralLinearGroup.ext
    intro r s
    rw [Matrix.GeneralLinearGroup.map_apply,
      GeneralLinearCoordinate.universalMatrixUnit_apply]
    change integralReconstructedVPoint p hp five_le_p
        (GeneralLinearCoordinate.entry (Fin 2) O r s) =
      integralReconstructedVUnit p hp five_le_p r s
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
      (integralReconstructedVUnit p hp five_le_p) r s
  calc
    integralReconstructedVPoint p hp five_le_p ((UG⁻¹) i j) =
        Matrix.GeneralLinearGroup.map
          (integralReconstructedVPoint p hp five_le_p).toRingHom
            UG⁻¹ i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = (Matrix.GeneralLinearGroup.map
          (integralReconstructedVPoint p hp five_le_p).toRingHom UG)⁻¹
            i j := by
          rw [Matrix.GeneralLinearGroup.map_inv]
    _ = (integralReconstructedVUnit p hp five_le_p)⁻¹ i j := by
          rw [hmap]

theorem integralReconstructedVPoint_chartV :
    integralReconstructedVPoint p hp five_le_p
        (integralAdjointQuotientAlgHom p hp
          (integralChartV p hp five_le_p)) =
      LaurentPolynomial.C
        (algebraMap A AV (integralChartV p hp five_le_p)) := by
  change integralReconstructedVPoint p hp five_le_p
      (integralAdjointQuotient p hp
        (integralChartV p hp five_le_p)) = _
  rw [integralAdjointQuotient_integralChartV, map_neg, map_mul]
  rw [show integralReconstructedVPoint p hp five_le_p (UG 0 1) =
      integralReconstructedVUnit p hp five_le_p 0 1 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
      (integralReconstructedVUnit p hp five_le_p) 0 1]
  rw [integralReconstructedVPoint_universalInverse]
  rw [integralReconstructedVUnit_apply,
    integralReconstructedVUnit_inv_apply]
  simp [integralNormalizedV, integralNormalizedVInv]

theorem integralReconstructedVPoint_chartV_isUnit :
    IsUnit (integralReconstructedVPoint p hp five_le_p
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p))) := by
  rw [integralReconstructedVPoint_chartV]
  exact IsUnit.map LaurentPolynomial.C
    (IsLocalization.Away.algebraMap_isUnit
      (integralChartV p hp five_le_p))

noncomputable def integralBVToLaurentO : BV →ₐ[O] LV :=
  IsLocalization.liftAlgHom
    (M := Submonoid.powers
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p)))
    (f := integralReconstructedVPoint p hp five_le_p) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (integralReconstructedVPoint_chartV_isUnit
        p hp five_le_p).pow n)

@[simp]
theorem integralBVToLaurentO_algebraMap (x : B) :
    integralBVToLaurentO p hp five_le_p (algebraMap B BV x) =
      integralReconstructedVPoint p hp five_le_p x := by
  exact IsLocalization.lift_eq _ x

theorem integralLaurentToBV_comp_integralBVToLaurentO :
    ((integralLaurentToBV p hp five_le_p).restrictScalars O).comp
        (integralBVToLaurentO p hp five_le_p) =
      AlgHom.id O BV := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p)))
  apply AlgHom.ext
  intro x
  change integralLaurentToBV p hp five_le_p
      (integralBVToLaurentO p hp five_le_p (algebraMap B BV x)) =
    algebraMap B BV x
  rw [integralBVToLaurentO_algebraMap]
  exact congrArg (fun f : B →ₐ[O] BV => f x)
    (integralLaurentToBV_reconstructedVPoint p hp five_le_p)

noncomputable def integralTotalVUniversalMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) BV :=
  Matrix.GeneralLinearGroup.map (algebraMap B BV) UG

theorem integralMap_normalizedVUnit :
    Matrix.GeneralLinearGroup.map
        (integralChartVMap p hp five_le_p).toRingHom
        (integralNormalizedVUnit p hp five_le_p) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
          (integralTotalBUnit p hp five_le_p)⁻¹ *
        integralTotalVUniversalMatrixUnit p hp five_le_p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    integralNormalizedVUnit_apply]
  change integralChartVMap p hp five_le_p
      (integralNormalizedV p hp five_le_p i j) = _
  rw [integralChartVMap_normalizedV]
  fin_cases i <;> fin_cases j <;>
    simp [integralTotalVUniversalMatrixUnit,
      Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def integralLocalizedAdjointVMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 3) AV :=
  Matrix.GeneralLinearGroup.map (algebraMap A AV)
    (integralAdjointImageMatrixUnit p hp)

@[simp]
theorem integralLocalizedAdjointVMatrixUnit_apply (i j : Fin 3) :
    integralLocalizedAdjointVMatrixUnit p hp five_le_p i j =
      algebraMap A AV (integralAdjointEntry p hp i j) := by
  rw [integralLocalizedAdjointVMatrixUnit,
    Matrix.GeneralLinearGroup.map_apply,
    integralAdjointImageMatrixUnit_apply]

theorem integralNormalizedVUnit_representation :
    GL2Adjoint.representation AV
        (integralNormalizedVUnit p hp five_le_p) =
      integralLocalizedAdjointVMatrixUnit p hp five_le_p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply integralChartVMap_injective p hp five_le_p
  calc
    integralChartVMap p hp five_le_p
        (GL2Adjoint.representation AV
          (integralNormalizedVUnit p hp five_le_p) i j) =
      Matrix.GeneralLinearGroup.map
        (integralChartVMap p hp five_le_p).toRingHom
        (GL2Adjoint.representation AV
          (integralNormalizedVUnit p hp five_le_p)) i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = GL2Adjoint.representation BV
        (Matrix.GeneralLinearGroup.map
          (integralChartVMap p hp five_le_p).toRingHom
          (integralNormalizedVUnit p hp five_le_p)) i j := by
          rw [GL2Adjoint.representation_map]
    _ = GL2Adjoint.representation BV
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (integralTotalBUnit p hp five_le_p)⁻¹ *
          integralTotalVUniversalMatrixUnit p hp five_le_p) i j := by
          rw [integralMap_normalizedVUnit]
    _ = (GL2Adjoint.representation BV
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (integralTotalBUnit p hp five_le_p)⁻¹) *
        GL2Adjoint.representation BV
          (integralTotalVUniversalMatrixUnit p hp five_le_p)) i j := by
          rw [map_mul]
    _ = GL2Adjoint.representation BV
        (integralTotalVUniversalMatrixUnit p hp five_le_p) i j := by
          rw [integralRepresentation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map (algebraMap B BV)
        (universalAdjointMatrix O) i j := by
          rw [integralTotalVUniversalMatrixUnit,
            GL2Adjoint.representation_map]
          rfl
    _ = integralTotalVAlgHom p hp five_le_p
        (universalAdjointMatrix O i j) := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = integralChartVMap p hp five_le_p
        (algebraMap A AV (integralAdjointEntry p hp i j)) := by
          rw [integralChartVMap_adjointEntry]
    _ = integralChartVMap p hp five_le_p
        (integralLocalizedAdjointVMatrixUnit p hp five_le_p i j) := by
          rw [integralLocalizedAdjointVMatrixUnit_apply]

theorem integralReconstructedVUnit_representation :
    GL2Adjoint.representation LV
        (integralReconstructedVUnit p hp five_le_p) =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C
        (integralLocalizedAdjointVMatrixUnit p hp five_le_p) := by
  calc
    GL2Adjoint.representation LV
        (integralReconstructedVUnit p hp five_le_p) =
      GL2Adjoint.representation LV
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (LaurentPowerMap.tUnit AV) *
          Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            (integralNormalizedVUnit p hp five_le_p)) := rfl
    _ = GL2Adjoint.representation LV
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (LaurentPowerMap.tUnit AV)) *
        GL2Adjoint.representation LV
          (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            (integralNormalizedVUnit p hp five_le_p)) := by
          rw [map_mul]
    _ = GL2Adjoint.representation LV
        (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
          (integralNormalizedVUnit p hp five_le_p)) := by
          rw [integralRepresentation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map LaurentPolynomial.C
        (GL2Adjoint.representation AV
          (integralNormalizedVUnit p hp five_le_p)) := by
          rw [GL2Adjoint.representation_map]
    _ = _ := by rw [integralNormalizedVUnit_representation]

theorem integralReconstructedVPoint_universalMatrixUnit :
    Matrix.GeneralLinearGroup.map
        (integralReconstructedVPoint p hp five_le_p).toRingHom UG =
      integralReconstructedVUnit p hp five_le_p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change integralReconstructedVPoint p hp five_le_p
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    integralReconstructedVUnit p hp five_le_p i j
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
    (integralReconstructedVUnit p hp five_le_p) i j

theorem integralReconstructedVPoint_universalAdjointMatrix
    (i j : Fin 3) :
    integralReconstructedVPoint p hp five_le_p
        (universalAdjointMatrix O i j) =
      GL2Adjoint.representation LV
        (integralReconstructedVUnit p hp five_le_p) i j := by
  calc
    integralReconstructedVPoint p hp five_le_p
        (universalAdjointMatrix O i j) =
      Matrix.GeneralLinearGroup.map
        (integralReconstructedVPoint p hp five_le_p).toRingHom
        (universalAdjointMatrix O) i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = GL2Adjoint.representation LV
        (Matrix.GeneralLinearGroup.map
          (integralReconstructedVPoint p hp five_le_p).toRingHom UG)
          i j := by
          rw [GL2Adjoint.representation_map]
          rfl
    _ = _ := by
          rw [integralReconstructedVPoint_universalMatrixUnit]

noncomputable def integralReconstructedVAdjointAlgHom : A →ₐ[O] LV :=
  (integralReconstructedVPoint p hp five_le_p).comp
    (integralAdjointQuotientAlgHom p hp)

noncomputable def integralLocalizedVCoefficientAlgHom : A →ₐ[O] LV :=
  (IsScalarTower.toAlgHom O AV LV).comp
    (IsScalarTower.toAlgHom O A AV)

theorem integralReconstructedVAdjointAlgHom_eq_localizedCoefficient :
    integralReconstructedVAdjointAlgHom p hp five_le_p =
      integralLocalizedVCoefficientAlgHom p hp five_le_p := by
  have hcomp :
      (integralReconstructedVAdjointAlgHom p hp five_le_p).comp
          (integralAdjointKernel p hp).mkAlgHom =
        (integralLocalizedVCoefficientAlgHom p hp five_le_p).comp
          (integralAdjointKernel p hp).mkAlgHom := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    change integralReconstructedVPoint p hp five_le_p
        (integralAdjointQuotient p hp
          ((integralAdjointKernel p hp).mkAlgHom
            (GeneralLinearCoordinate.entry (Fin 3) O i j))) =
      LaurentPolynomial.C
        (algebraMap A AV
          ((integralAdjointKernel p hp).mkAlgHom
            (GeneralLinearCoordinate.entry (Fin 3) O i j)))
    change integralReconstructedVPoint p hp five_le_p
        (integralAdjointQuotient p hp
          (integralAdjointEntry p hp i j)) =
      LaurentPolynomial.C
        (algebraMap A AV (integralAdjointEntry p hp i j))
    rw [integralAdjointQuotient_integralAdjointEntry,
      integralReconstructedVPoint_universalAdjointMatrix,
      integralReconstructedVUnit_representation,
      Matrix.GeneralLinearGroup.map_apply,
      integralLocalizedAdjointVMatrixUnit_apply]
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (integralAdjointKernel p hp).mkAlgHom_surjective x
  exact congrArg
    (fun f : GeneralLinearCoordinate.Coordinate (Fin 3) O →ₐ[O] LV => f y)
    hcomp

theorem integralBVToLaurentO_chartVMap_algebraMap (x : A) :
    integralBVToLaurentO p hp five_le_p
        (integralChartVMap p hp five_le_p (algebraMap A AV x)) =
      LaurentPolynomial.C (algebraMap A AV x) := by
  rw [integralChartVMap_algebraMap,
    integralBVToLaurentO_algebraMap]
  exact congrArg (fun f : A →ₐ[O] LV => f x)
    (integralReconstructedVAdjointAlgHom_eq_localizedCoefficient
      p hp five_le_p)

theorem integralBVToLaurentO_comp_integralChartVMap :
    (integralBVToLaurentO p hp five_le_p).comp
        (integralChartVMap p hp five_le_p) =
      IsScalarTower.toAlgHom O AV LV := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (integralChartV p hp five_le_p))
  apply AlgHom.ext
  intro x
  change integralBVToLaurentO p hp five_le_p
      (integralChartVMap p hp five_le_p (algebraMap A AV x)) =
    LaurentPolynomial.C (algebraMap A AV x)
  exact integralBVToLaurentO_chartVMap_algebraMap p hp five_le_p x

noncomputable def integralBVToLaurent : BV →ₐ[AV] LV where
  toRingHom := (integralBVToLaurentO p hp five_le_p).toRingHom
  commutes' r := by
    change integralBVToLaurentO p hp five_le_p
        (integralChartVMap p hp five_le_p r) =
      LaurentPolynomial.C r
    exact congrArg (fun f : AV →ₐ[O] LV => f r)
      (integralBVToLaurentO_comp_integralChartVMap
        p hp five_le_p)

@[simp]
theorem integralBVToLaurent_algebraMap (x : B) :
    integralBVToLaurent p hp five_le_p (algebraMap B BV x) =
      integralReconstructedVPoint p hp five_le_p x :=
  integralBVToLaurentO_algebraMap p hp five_le_p x

theorem integralBVToLaurent_totalBUnit :
    integralBVToLaurent p hp five_le_p
        (integralTotalBUnit p hp five_le_p : BV) =
      LaurentPolynomial.T 1 := by
  rw [integralTotalBUnit_val,
    integralBVToLaurent_algebraMap]
  rw [show integralReconstructedVPoint p hp five_le_p (UG 0 1) =
      integralReconstructedVUnit p hp five_le_p 0 1 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
      (integralReconstructedVUnit p hp five_le_p) 0 1]
  rw [integralReconstructedVUnit_apply]
  simp [integralNormalizedV]

theorem integralBVToLaurent_comp_integralLaurentToBV :
    (integralBVToLaurent p hp five_le_p).comp
        (integralLaurentToBV p hp five_le_p) =
      AlgHom.id AV LV := by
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
  change integralBVToLaurent p hp five_le_p
      (integralLaurentToBV p hp five_le_p
        (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1
  rw [integralLaurentToBV_T,
    integralBVToLaurent_totalBUnit]

theorem integralLaurentToBV_comp_integralBVToLaurent :
    (integralLaurentToBV p hp five_le_p).comp
        (integralBVToLaurent p hp five_le_p) =
      AlgHom.id AV BV := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : BV →ₐ[O] BV => f x)
    (integralLaurentToBV_comp_integralBVToLaurentO
      p hp five_le_p)

noncomputable def integralChartVAlgEquiv : LV ≃ₐ[AV] BV where
  toFun := integralLaurentToBV p hp five_le_p
  invFun := integralBVToLaurent p hp five_le_p
  left_inv x := congrArg (fun f : LV →ₐ[AV] LV => f x)
    (integralBVToLaurent_comp_integralLaurentToBV p hp five_le_p)
  right_inv x := congrArg (fun f : BV →ₐ[AV] BV => f x)
    (integralLaurentToBV_comp_integralBVToLaurent p hp five_le_p)
  map_mul' := map_mul (integralLaurentToBV p hp five_le_p)
  map_add' := map_add (integralLaurentToBV p hp five_le_p)
  commutes' := (integralLaurentToBV p hp five_le_p).commutes

theorem integralChartV_faithfullyFlat :
    Module.FaithfullyFlat AV BV := by
  -- Mathlib v4.34: Laurent polynomials are a structure, so go through the coefficient equivalence.
  haveI : Module.FaithfullyFlat AV (ℤ →₀ AV) :=
    Module.FaithfullyFlat.finsupp (R := AV) ℤ
  letI : Module.FaithfullyFlat AV LV :=
    Module.FaithfullyFlat.of_linearEquiv AV (ℤ →₀ AV)
      (AddMonoidAlgebra.coeffLinearEquiv AV (S := AV) (M := ℤ))
  exact Module.FaithfullyFlat.of_linearEquiv AV LV
    (integralChartVAlgEquiv p hp five_le_p).symm.toLinearEquiv

noncomputable local instance integralAdjointQuotientVAlgebraProbe :
    Algebra A B :=
  (integralAdjointQuotientAlgHom p hp).toRingHom.toAlgebra

local instance integralAdjointQuotientVScalarTowerProbe :
    IsScalarTower O A B :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((integralAdjointQuotientAlgHom p hp).commutes r).symm

local notation "TBV" => AV ⊗[A] B

noncomputable local instance integralTensorVRightAlgebraProbe :
    Algebra B TBV := Algebra.TensorProduct.rightAlgebra

noncomputable def integralTensorVToBVAlgEquiv : TBV ≃ₐ[B] BV :=
  IsLocalization.Away.tensorRightEquiv B
    (integralChartV p hp five_le_p) AV

theorem integralTensorVToBVAlgEquiv_algebraMap_AV (r : AV) :
    integralTensorVToBVAlgEquiv p hp five_le_p
        (algebraMap AV TBV r) =
      integralChartVMap p hp five_le_p r := by
  let f : AV →+* BV :=
    (integralTensorVToBVAlgEquiv p hp five_le_p).toRingEquiv.toRingHom.comp
      (algebraMap AV TBV)
  have hf : f = (integralChartVMap p hp five_le_p).toRingHom := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (integralChartV p hp five_le_p))
    ext x
    change integralTensorVToBVAlgEquiv p hp five_le_p
        (algebraMap AV TBV (algebraMap A AV x)) =
      integralChartVMap p hp five_le_p (algebraMap A AV x)
    calc
      integralTensorVToBVAlgEquiv p hp five_le_p
          (algebraMap AV TBV (algebraMap A AV x)) =
        integralTensorVToBVAlgEquiv p hp five_le_p
          (algebraMap B TBV (integralAdjointQuotientAlgHom p hp x)) := by
            congr 1
            change (algebraMap A AV x) ⊗ₜ[A] (1 : B) =
              (1 : AV) ⊗ₜ[A] algebraMap A B x
            rw [Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      _ = algebraMap B BV (integralAdjointQuotientAlgHom p hp x) :=
        (integralTensorVToBVAlgEquiv p hp five_le_p).commutes _
      _ = integralChartVMap p hp five_le_p (algebraMap A AV x) :=
        (integralChartVMap_algebraMap p hp five_le_p x).symm
  exact congrArg (fun h : AV →+* BV => h r) hf

noncomputable def integralTensorVToBVLinearEquiv :
    TBV ≃ₗ[AV] BV where
  toFun := integralTensorVToBVAlgEquiv p hp five_le_p
  invFun := (integralTensorVToBVAlgEquiv p hp five_le_p).symm
  left_inv := (integralTensorVToBVAlgEquiv p hp five_le_p).left_inv
  right_inv := (integralTensorVToBVAlgEquiv p hp five_le_p).right_inv
  map_add' := map_add (integralTensorVToBVAlgEquiv p hp five_le_p)
  map_smul' r x := by
    rw [RingHom.id_apply]
    change integralTensorVToBVAlgEquiv p hp five_le_p (r • x) =
      r • integralTensorVToBVAlgEquiv p hp five_le_p x
    rw [show r • x = algebraMap AV TBV r * x by
      exact Algebra.smul_def r x]
    rw [show r • integralTensorVToBVAlgEquiv p hp five_le_p x =
        algebraMap AV BV r *
          integralTensorVToBVAlgEquiv p hp five_le_p x by
      exact Algebra.smul_def r
        (integralTensorVToBVAlgEquiv p hp five_le_p x)]
    rw [map_mul, integralTensorVToBVAlgEquiv_algebraMap_AV]
    rfl

theorem integralChartV_baseChange_faithfullyFlat :
    Module.FaithfullyFlat AV TBV := by
  letI : Module.FaithfullyFlat AV BV :=
    integralChartV_faithfullyFlat p hp five_le_p
  exact Module.FaithfullyFlat.of_linearEquiv AV BV
    (integralTensorVToBVLinearEquiv p hp five_le_p)


end IntegralChartV

end GL2AdjointIntegralModel
end VasiuICM
