import RequestProject.Vasiu.StandardModularPGL2Fppf

/-!
# The first integral chart of GL2 to PGL2

For `p >= 5`, the first invariant principal chart of the actual integral
adjoint quotient is a Laurent extension.  The proof reconstructs an explicit
normalized `GL₂` matrix from the adjoint coordinates, proves its displayed
matrix is an inverse over the localized quotient ring, and restores the
scalar coordinate as a Laurent variable.

The final theorem proves faithful flatness of the actual base-changed
coordinate map on this chart, ready for finite-cover descent.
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

noncomputable local instance integralGL2HopfProbe : HopfAlgebra O C2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) O

noncomputable local instance integralGL3HopfProbe : HopfAlgebra O
    (GeneralLinearCoordinate.Coordinate (Fin 3) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) O

theorem universalAdjointMatrix_00 :
    universalAdjointMatrix O 0 0 =
      UG 0 0 * (UG⁻¹) 0 0 - UG 0 1 * (UG⁻¹) 1 0 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 0 1))).1 0 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 0 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 0) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single, sub_eq_add_neg]

theorem universalAdjointMatrix_02 :
    universalAdjointMatrix O 0 2 = UG 0 1 * (UG⁻¹) 0 0 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 2 1))).1 0 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 2 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 0) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_20 :
    universalAdjointMatrix O 2 0 =
      UG 1 0 * (UG⁻¹) 0 0 - UG 1 1 * (UG⁻¹) 1 0 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 0 1))).1 1 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 0 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 1 0) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single, sub_eq_add_neg]

theorem universalAdjointMatrix_22 :
    universalAdjointMatrix O 2 2 = UG 1 1 * (UG⁻¹) 0 0 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 2 1))).1 1 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 2 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 1 0) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_10 :
    universalAdjointMatrix O 1 0 =
      UG 0 0 * (UG⁻¹) 0 1 - UG 0 1 * (UG⁻¹) 1 1 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 0 1))).1 0 1 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 0 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 1) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single, sub_eq_add_neg]

theorem universalAdjointMatrix_01 :
    universalAdjointMatrix O 0 1 = UG 0 0 * (UG⁻¹) 1 0 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 1 1))).1 0 0 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 1 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 0) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single]

theorem universalAdjointMatrix_11 :
    universalAdjointMatrix O 1 1 = UG 0 0 * (UG⁻¹) 1 1 := by
  rw [universalAdjointMatrix, GL2Adjoint.representation_apply_eq_coord]
  change (GL2Adjoint.conjugate UG
    ((GL2Adjoint.sl2CoordLinearEquiv _).symm (Pi.single 1 1))).1 0 1 = _
  change (((UG : Matrix (Fin 2) (Fin 2) C2) *
    ((GL2Adjoint.sl2CoordLinearEquiv C2).symm (Pi.single 1 1)).1 *
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
        Matrix (Fin 2) (Fin 2) C2)) 0 1) = _
  simp [GL2Adjoint.sl2CoordLinearEquiv, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.single]

theorem half_universalAdjointMatrix_20 (five_le_p : 5 ≤ p) :
    half p hp five_le_p • universalAdjointMatrix O 2 0 =
      UG 1 0 * (UG⁻¹) 0 0 := by
  rw [universalAdjointMatrix_20]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) C2 => M 1 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [Algebra.smul_def]
  let A : C2 := UG 1 0 * (UG⁻¹) 0 0
  let B : C2 := UG 1 1 * (UG⁻¹) 1 0
  change A + B = 0 at hmul
  change algebraMap O C2 (half p hp five_le_p) * (A - B) = A
  calc
    algebraMap O C2 (half p hp five_le_p) * (A - B) =
        (algebraMap O C2 (half p hp five_le_p) +
          algebraMap O C2 (half p hp five_le_p)) * A -
            algebraMap O C2 (half p hp five_le_p) * (A + B) := by ring
    _ = A := by
      rw [hmul, mul_zero, sub_zero, ← map_add, half_add_half, map_one, one_mul]

theorem half_universalAdjointMatrix_10 (five_le_p : 5 ≤ p) :
    half p hp five_le_p • universalAdjointMatrix O 1 0 =
      UG 0 0 * (UG⁻¹) 0 1 := by
  rw [universalAdjointMatrix_10]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 1) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [Algebra.smul_def]
  let A : C2 := UG 0 0 * (UG⁻¹) 0 1
  let B : C2 := UG 0 1 * (UG⁻¹) 1 1
  change A + B = 0 at hmul
  change algebraMap O C2 (half p hp five_le_p) * (A - B) = A
  calc
    algebraMap O C2 (half p hp five_le_p) * (A - B) =
        (algebraMap O C2 (half p hp five_le_p) +
          algebraMap O C2 (half p hp five_le_p)) * A -
            algebraMap O C2 (half p hp five_le_p) * (A + B) := by ring
    _ = A := by
      rw [hmul, mul_zero, sub_zero, ← map_add, half_add_half, map_one, one_mul]

@[simp]
theorem integralAdjointQuotient_integralAdjointEntry (i j : Fin 3) :
    integralAdjointQuotient p hp (integralAdjointEntry p hp i j) =
      universalAdjointMatrix O i j := by
  rw [integralAdjointEntry, integralAdjointQuotient_mk]
  exact coordinatePullback_entry O i j

theorem integralAdjointQuotient_integralChartU
    (five_le_p : 5 ≤ p) :
    integralAdjointQuotient p hp (integralChartU p hp five_le_p) =
      UG 0 0 * (UG⁻¹) 0 0 := by
  rw [integralChartU, map_smul, map_add, map_one,
    integralAdjointQuotient_integralAdjointEntry,
    universalAdjointMatrix_00]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [← hmul, Algebra.smul_def]
  let A : C2 := UG 0 0 * (UG⁻¹) 0 0
  let B : C2 := UG 0 1 * (UG⁻¹) 1 0
  change algebraMap O C2 (half p hp five_le_p) * (A - B + (A + B)) = A
  calc
    algebraMap O C2 (half p hp five_le_p) * (A - B + (A + B)) =
        (algebraMap O C2 (half p hp five_le_p) +
          algebraMap O C2 (half p hp five_le_p)) * A := by ring
    _ = A := by rw [← map_add, half_add_half, map_one, one_mul]

theorem integralAdjointQuotient_integralChartV
    (five_le_p : 5 ≤ p) :
    integralAdjointQuotient p hp (integralChartV p hp five_le_p) =
      -(UG 0 1 * (UG⁻¹) 1 0) := by
  rw [integralChartV, map_smul, map_sub, map_one,
    integralAdjointQuotient_integralAdjointEntry,
    universalAdjointMatrix_00]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) C2) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) C2) :
            Matrix (Fin 2) (Fin 2) C2) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) C2 => M 0 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hmul
  rw [← hmul, Algebra.smul_def]
  let A : C2 := UG 0 0 * (UG⁻¹) 0 0
  let B : C2 := UG 0 1 * (UG⁻¹) 1 0
  change algebraMap O C2 (half p hp five_le_p) * (A - B - (A + B)) = -B
  calc
    algebraMap O C2 (half p hp five_le_p) * (A - B - (A + B)) =
        -(algebraMap O C2 (half p hp five_le_p) +
          algebraMap O C2 (half p hp five_le_p)) * B := by ring
    _ = -B := by rw [← map_add, half_add_half, map_one, neg_one_mul]

section IntegralChartU

variable (five_le_p : 5 ≤ p)

abbrev IntegralAdjointCoord := (integralPGL2 p hp).Coord

local notation "A" => IntegralAdjointCoord p hp
local notation "B" => C2
local notation "AU" => Localization.Away (integralChartU p hp five_le_p)

noncomputable def integralAdjointQuotientAlgHom : A →ₐ[O] B :=
  AlgHomClass.toAlgHom (integralAdjointQuotient p hp)

local notation "BU" =>
  Localization.Away
    (integralAdjointQuotientAlgHom p hp
      (integralChartU p hp five_le_p))

noncomputable def integralChartUMap : AU →ₐ[O] BU :=
  Localization.awayMapₐ (integralAdjointQuotientAlgHom p hp)
    (integralChartU p hp five_le_p)

noncomputable def integralTotalAlgHom : B →ₐ[O] BU :=
  IsScalarTower.toAlgHom O B BU

@[simp]
theorem integralTotalAlgHom_apply (x : B) :
    integralTotalAlgHom p hp five_le_p x = algebraMap B BU x := rfl

theorem integralChartUMap_injective :
    Function.Injective (integralChartUMap p hp five_le_p) := by
  apply IsLocalization.Away.mapₐ_injective_of_injective
  exact Ideal.kerLiftAlg_injective
    (adjointBialgHom O :
      GeneralLinearCoordinate.Coordinate (Fin 3) O →ₐ[O] B)

@[simp]
theorem integralChartUMap_algebraMap (x : A) :
    integralChartUMap p hp five_le_p (algebraMap A AU x) =
      algebraMap B BU (integralAdjointQuotient p hp x) := by
  unfold integralChartUMap Localization.awayMapₐ
    IsLocalization.Away.mapₐ
  exact IsLocalization.map_eq
    (R := A) (S := AU) (P := B) (Q := BU)
    (M := Submonoid.powers (integralChartU p hp five_le_p))
    (T := Submonoid.powers
      (integralAdjointQuotientAlgHom p hp
        (integralChartU p hp five_le_p)))
    (g := (integralAdjointQuotientAlgHom p hp).toRingHom)
    (by
      rintro y ⟨n, rfl⟩
      exact ⟨n, by simp⟩) x

theorem integralTotal_chartU_isUnit :
    IsUnit (algebraMap B BU
      (integralAdjointQuotientAlgHom p hp
        (integralChartU p hp five_le_p))) :=
  IsLocalization.Away.algebraMap_isUnit
    (integralAdjointQuotientAlgHom p hp
      (integralChartU p hp five_le_p))

theorem integralTotal_a_isUnit :
    IsUnit (algebraMap B BU (UG 0 0)) := by
  have hu := integralTotal_chartU_isUnit p hp five_le_p
  change IsUnit (algebraMap B BU
    (integralAdjointQuotient p hp
      (integralChartU p hp five_le_p))) at hu
  rw [integralAdjointQuotient_integralChartU, map_mul] at hu
  exact (IsUnit.mul_iff.mp hu).1

theorem integralTotal_alpha_isUnit :
    IsUnit (algebraMap B BU ((UG⁻¹) 0 0)) := by
  have hu := integralTotal_chartU_isUnit p hp five_le_p
  change IsUnit (algebraMap B BU
    (integralAdjointQuotient p hp
      (integralChartU p hp five_le_p))) at hu
  rw [integralAdjointQuotient_integralChartU, map_mul] at hu
  exact (IsUnit.mul_iff.mp hu).2

noncomputable def integralTotalAUnit : BUˣ :=
  (integralTotal_a_isUnit p hp five_le_p).unit

noncomputable def integralTotalAlphaUnit : BUˣ :=
  (integralTotal_alpha_isUnit p hp five_le_p).unit

@[simp]
theorem integralTotalAUnit_val :
    (integralTotalAUnit p hp five_le_p : BU) =
      algebraMap B BU (UG 0 0) :=
  IsUnit.unit_spec _

@[simp]
theorem integralTotalAlphaUnit_val :
    (integralTotalAlphaUnit p hp five_le_p : BU) =
      algebraMap B BU ((UG⁻¹) 0 0) :=
  IsUnit.unit_spec _

@[simp]
theorem integralChartUMap_adjointEntry (i j : Fin 3) :
    integralChartUMap p hp five_le_p
        (algebraMap A AU (integralAdjointEntry p hp i j)) =
      integralTotalAlgHom p hp five_le_p
        (universalAdjointMatrix O i j) := by
  rw [integralChartUMap_algebraMap,
    integralAdjointQuotient_integralAdjointEntry]
  rfl

@[simp]
theorem integralChartUMap_half_adjointEntry_20 :
    integralChartUMap p hp five_le_p
        (half p hp five_le_p •
          algebraMap A AU (integralAdjointEntry p hp 2 0)) =
      integralTotalAlgHom p hp five_le_p
        (UG 1 0 * (UG⁻¹) 0 0) := by
  rw [map_smul, integralChartUMap_adjointEntry,
    ← map_smul (integralTotalAlgHom p hp five_le_p),
    half_universalAdjointMatrix_20]

@[simp]
theorem integralChartUMap_half_adjointEntry_10 :
    integralChartUMap p hp five_le_p
        (half p hp five_le_p •
          algebraMap A AU (integralAdjointEntry p hp 1 0)) =
      integralTotalAlgHom p hp five_le_p
        (UG 0 0 * (UG⁻¹) 0 1) := by
  rw [map_smul, integralChartUMap_adjointEntry,
    ← map_smul (integralTotalAlgHom p hp five_le_p),
    half_universalAdjointMatrix_10]

noncomputable def integralBaseUUnit : AUˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (integralChartU p hp five_le_p)).unit

@[simp]
theorem integralBaseUUnit_val :
    (integralBaseUUnit p hp five_le_p : AU) =
      algebraMap A AU (integralChartU p hp five_le_p) :=
  IsUnit.unit_spec _

noncomputable def integralMappedBaseUUnit : BUˣ :=
  Units.map (integralChartUMap p hp five_le_p).toRingHom
    (integralBaseUUnit p hp five_le_p)

@[simp]
theorem integralChartUMap_baseUUnit_inv :
    integralChartUMap p hp five_le_p
        (↑((integralBaseUUnit p hp five_le_p)⁻¹) : AU) =
      (↑((integralMappedBaseUUnit p hp five_le_p)⁻¹) : BU) := rfl

theorem integralMappedBaseUUnit_val :
    (integralMappedBaseUUnit p hp five_le_p : BU) =
      integralTotalAlgHom p hp five_le_p
        (UG 0 0 * (UG⁻¹) 0 0) := by
  change integralChartUMap p hp five_le_p
      (integralBaseUUnit p hp five_le_p : AU) = _
  rw [integralBaseUUnit_val, integralChartUMap_algebraMap,
    integralAdjointQuotient_integralChartU]
  rfl

theorem integralMappedBaseUUnit_val_expanded :
    (integralMappedBaseUUnit p hp five_le_p : BU) =
      algebraMap B BU (UG 0 0) * algebraMap B BU ((UG⁻¹) 0 0) := by
  rw [integralMappedBaseUUnit_val, map_mul]
  rfl

theorem integralMappedBaseUUnit_eq_mul :
    integralMappedBaseUUnit p hp five_le_p =
      integralTotalAUnit p hp five_le_p *
        integralTotalAlphaUnit p hp five_le_p := by
  apply Units.ext
  simp [integralMappedBaseUUnit_val_expanded]

noncomputable def integralNormalizedU :
    Matrix (Fin 2) (Fin 2) AU :=
  !![1,
      algebraMap A AU (integralAdjointEntry p hp 0 2) *
        (↑((integralBaseUUnit p hp five_le_p)⁻¹) : AU);
     (half p hp five_le_p •
        algebraMap A AU (integralAdjointEntry p hp 2 0)) *
        (↑((integralBaseUUnit p hp five_le_p)⁻¹) : AU),
      algebraMap A AU (integralAdjointEntry p hp 2 2) *
        (↑((integralBaseUUnit p hp five_le_p)⁻¹) : AU)]

noncomputable def integralNormalizedUInv :
    Matrix (Fin 2) (Fin 2) AU :=
  !![algebraMap A AU (integralChartU p hp five_le_p),
      half p hp five_le_p •
        algebraMap A AU (integralAdjointEntry p hp 1 0);
     algebraMap A AU (integralAdjointEntry p hp 0 1),
      algebraMap A AU (integralAdjointEntry p hp 1 1)]

theorem integralCancel_totalAlphaUnit (x : BU) :
    x * (integralTotalAlphaUnit p hp five_le_p : BU) *
        ((↑((integralTotalAlphaUnit p hp five_le_p)⁻¹) : BU) *
          (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU)) =
      (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) * x := by
  calc
    x * (integralTotalAlphaUnit p hp five_le_p : BU) *
        ((↑((integralTotalAlphaUnit p hp five_le_p)⁻¹) : BU) *
          (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU)) =
      x * ((integralTotalAlphaUnit p hp five_le_p : BU) *
          (↑((integralTotalAlphaUnit p hp five_le_p)⁻¹) : BU)) *
        (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]; ring

theorem integralChartUMap_normalizedU (i j : Fin 2) :
    integralChartUMap p hp five_le_p
        (integralNormalizedU p hp five_le_p i j) =
      (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
        algebraMap B BU (UG i j) := by
  fin_cases i <;> fin_cases j
  · simp [integralNormalizedU]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    rw [← integralTotalAUnit_val]
    exact (Units.inv_mul _).symm
  · simp [integralNormalizedU,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_02,
      integralChartUMap_baseUUnit_inv,
      integralMappedBaseUUnit_eq_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← integralTotalAlphaUnit_val]
    exact integralCancel_totalAlphaUnit p hp five_le_p _
  · simp [integralNormalizedU,
      integralChartUMap_baseUUnit_inv,
      integralMappedBaseUUnit_eq_mul]
    rw [← smul_mul_assoc]
    change (half p hp five_le_p •
      integralTotalAlgHom p hp five_le_p
        (universalAdjointMatrix O 2 0)) *
      ((↑((integralTotalAlphaUnit p hp five_le_p)⁻¹) : BU) *
        (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU)) = _
    rw [← map_smul (integralTotalAlgHom p hp five_le_p),
      half_universalAdjointMatrix_20, map_mul]
    change (algebraMap B BU (UG 1 0) *
        algebraMap B BU ((UG⁻¹) 0 0)) *
      ((↑((integralTotalAlphaUnit p hp five_le_p)⁻¹) : BU) *
        (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU)) = _
    rw [← integralTotalAlphaUnit_val]
    rw [← GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact integralCancel_totalAlphaUnit p hp five_le_p _
  · simp [integralNormalizedU,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_22,
      integralChartUMap_baseUUnit_inv,
      integralMappedBaseUUnit_eq_mul]
    rw [← Matrix.GeneralLinearGroup.coe_inv]
    rw [← integralTotalAlphaUnit_val]
    exact integralCancel_totalAlphaUnit p hp five_le_p _

theorem integralChartUMap_normalizedUInv (i j : Fin 2) :
    integralChartUMap p hp five_le_p
        (integralNormalizedUInv p hp five_le_p i j) =
      (integralTotalAUnit p hp five_le_p : BU) *
        algebraMap B BU ((UG⁻¹) i j) := by
  fin_cases i <;> fin_cases j
  · simp [integralNormalizedUInv,
      integralAdjointQuotient_integralChartU]
  · simp [integralNormalizedUInv]
    change half p hp five_le_p •
      integralTotalAlgHom p hp five_le_p
        (universalAdjointMatrix O 1 0) = _
    rw [← map_smul (integralTotalAlgHom p hp five_le_p),
      half_universalAdjointMatrix_10, map_mul]
    change algebraMap B BU (UG 0 0) * algebraMap B BU ((UG⁻¹) 0 1) = _
    rw [← integralTotalAUnit_val]
    rfl
  · simp [integralNormalizedUInv,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_01]
  · simp [integralNormalizedUInv,
      integralAdjointQuotient_integralAdjointEntry,
      universalAdjointMatrix_11]

theorem integralNormalizedU_mul_integralNormalizedUInv :
    integralNormalizedU p hp five_le_p *
      integralNormalizedUInv p hp five_le_p = 1 := by
  ext i j
  apply integralChartUMap_injective p hp five_le_p
  have hmap_one_entry :
      integralChartUMap p hp five_le_p
          ((1 : Matrix (Fin 2) (Fin 2) AU) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    integralChartUMap_normalizedU,
    integralChartUMap_normalizedUInv]
  have hmat :
      (UG : Matrix (Fin 2) (Fin 2) B) *
          ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) :
            Matrix (Fin 2) (Fin 2) B) = 1 := by
    exact congrArg Units.val (show UG * UG⁻¹ = 1 by simp)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j) hmat
  have hentry' := congrArg
    (integralTotalAlgHom p hp five_le_p) hentry
  have hentry'' :
      (∑ x, algebraMap B BU (UG i x) *
          algebraMap B BU ((UG⁻¹) x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        integralTotalAlgHom_apply] using hentry'
  calc
    (∑ x, ((↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
          algebraMap B BU (UG i x)) *
        ((integralTotalAUnit p hp five_le_p : BU) *
          algebraMap B BU ((UG⁻¹) x j))) =
      ∑ x, algebraMap B BU (UG i x) *
        algebraMap B BU ((UG⁻¹) x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
                algebraMap B BU (UG i x)) *
                ((integralTotalAUnit p hp five_le_p : BU) *
                  algebraMap B BU ((UG⁻¹) x j)) =
              ((↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
                (integralTotalAUnit p hp five_le_p : BU)) *
                (algebraMap B BU (UG i x) *
                  algebraMap B BU ((UG⁻¹) x j)) := by ring
            _ = _ := by rw [Units.inv_mul, one_mul]
    _ = if i = j then 1 else 0 := hentry''

theorem integralNormalizedUInv_mul_integralNormalizedU :
    integralNormalizedUInv p hp five_le_p *
      integralNormalizedU p hp five_le_p = 1 := by
  ext i j
  apply integralChartUMap_injective p hp five_le_p
  have hmap_one_entry :
      integralChartUMap p hp five_le_p
          ((1 : Matrix (Fin 2) (Fin 2) AU) i j) =
        (if i = j then 1 else 0) := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hmap_one_entry]
  simp only [Matrix.mul_apply, map_sum, map_mul,
    integralChartUMap_normalizedU,
    integralChartUMap_normalizedUInv]
  have hmat :
      ((UG⁻¹ : Matrix.GeneralLinearGroup (Fin 2) B) :
          Matrix (Fin 2) (Fin 2) B) *
        (UG : Matrix (Fin 2) (Fin 2) B) = 1 := by
    exact congrArg Units.val (show UG⁻¹ * UG = 1 by simp)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j) hmat
  have hentry' := congrArg
    (integralTotalAlgHom p hp five_le_p) hentry
  have hentry'' :
      (∑ x, algebraMap B BU ((UG⁻¹) i x) *
          algebraMap B BU (UG x j)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij,
        integralTotalAlgHom_apply] using hentry'
  calc
    (∑ x, ((integralTotalAUnit p hp five_le_p : BU) *
          algebraMap B BU ((UG⁻¹) i x)) *
        ((↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
          algebraMap B BU (UG x j))) =
      ∑ x, algebraMap B BU ((UG⁻¹) i x) *
        algebraMap B BU (UG x j) := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ((integralTotalAUnit p hp five_le_p : BU) *
                algebraMap B BU ((UG⁻¹) i x)) *
                ((↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
                  algebraMap B BU (UG x j)) =
              ((integralTotalAUnit p hp five_le_p : BU) *
                (↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU)) *
                (algebraMap B BU ((UG⁻¹) i x) *
                  algebraMap B BU (UG x j)) := by ring
            _ = _ := by rw [Units.mul_inv, one_mul]
    _ = if i = j then 1 else 0 := hentry''

/-- The normalized matrix is an actual integral `GL₂` point on the
`U`-chart. -/
noncomputable def integralNormalizedUUnit :
    Matrix.GeneralLinearGroup (Fin 2) AU :=
  Matrix.GeneralLinearGroup.mk'' (integralNormalizedU p hp five_le_p)
    (Matrix.isUnit_det_of_right_inverse
      (integralNormalizedU_mul_integralNormalizedUInv p hp five_le_p))

@[simp]
theorem integralNormalizedUUnit_apply (i j : Fin 2) :
    integralNormalizedUUnit p hp five_le_p i j =
      integralNormalizedU p hp five_le_p i j := rfl

theorem integralNormalizedUUnit_inv_val :
    (((integralNormalizedUUnit p hp five_le_p)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) AU) :
      Matrix (Fin 2) (Fin 2) AU) =
        integralNormalizedUInv p hp five_le_p := by
  have hinv_mul :
      (((integralNormalizedUUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AU) :
        Matrix (Fin 2) (Fin 2) AU) *
          integralNormalizedU p hp five_le_p = 1 := by
    exact congrArg Units.val
      (show (integralNormalizedUUnit p hp five_le_p)⁻¹ *
        integralNormalizedUUnit p hp five_le_p = 1 by simp)
  calc
    (((integralNormalizedUUnit p hp five_le_p)⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) AU) :
      Matrix (Fin 2) (Fin 2) AU) =
        (((integralNormalizedUUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AU) :
        Matrix (Fin 2) (Fin 2) AU) * 1 := by rw [mul_one]
    _ = (((integralNormalizedUUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AU) :
        Matrix (Fin 2) (Fin 2) AU) *
          (integralNormalizedU p hp five_le_p *
            integralNormalizedUInv p hp five_le_p) := by
          rw [integralNormalizedU_mul_integralNormalizedUInv]
    _ = ((((integralNormalizedUUnit p hp five_le_p)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) AU) :
        Matrix (Fin 2) (Fin 2) AU) *
          integralNormalizedU p hp five_le_p) *
            integralNormalizedUInv p hp five_le_p := by
          rw [Matrix.mul_assoc]
    _ = integralNormalizedUInv p hp five_le_p := by
          rw [hinv_mul, one_mul]

@[simp]
theorem integralNormalizedUUnit_inv_apply (i j : Fin 2) :
    (integralNormalizedUUnit p hp five_le_p)⁻¹ i j =
      integralNormalizedUInv p hp five_le_p i j := by
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) AU => M i j)
    (integralNormalizedUUnit_inv_val p hp five_le_p)

local notation "LU" => LaurentPolynomial AU

noncomputable local instance integralChartUAlgebraProbe : Algebra AU BU :=
  (integralChartUMap p hp five_le_p).toRingHom.toAlgebra

local instance integralChartUScalarTowerProbe : IsScalarTower O AU BU :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((integralChartUMap p hp five_le_p).commutes r).symm

local instance integralPolynomialLaurentScalarTowerProbe :
    IsScalarTower AU (Polynomial AU) LU :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change LaurentPolynomial.C r = Polynomial.toLaurent (Polynomial.C r)
    rw [Polynomial.toLaurent_C]

noncomputable def integralReconstructedUUnit :
    Matrix.GeneralLinearGroup (Fin 2) LU :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (LaurentPowerMap.tUnit AU) *
    Matrix.GeneralLinearGroup.map LaurentPolynomial.C
      (integralNormalizedUUnit p hp five_le_p)

@[simp]
theorem integralReconstructedUUnit_apply (i j : Fin 2) :
    integralReconstructedUUnit p hp five_le_p i j =
      LaurentPolynomial.T 1 *
        LaurentPolynomial.C (integralNormalizedU p hp five_le_p i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [integralReconstructedUUnit, Matrix.mul_apply,
      Fin.sum_univ_two, LaurentPowerMap.tUnit]

@[simp]
theorem integralReconstructedUUnit_inv_apply (i j : Fin 2) :
    (integralReconstructedUUnit p hp five_le_p)⁻¹ i j =
      LaurentPolynomial.T (-1) *
        LaurentPolynomial.C
          (integralNormalizedUInv p hp five_le_p i j) := by
  have hrecon : (integralReconstructedUUnit p hp five_le_p)⁻¹ =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C
          ((integralNormalizedUUnit p hp five_le_p)⁻¹) *
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          ((LaurentPowerMap.tUnit AU)⁻¹) := by
    rw [integralReconstructedUUnit, mul_inv_rev]
    rw [← Matrix.GeneralLinearGroup.map_inv]
    rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2))
      (LaurentPowerMap.tUnit AU)]
  rw [hrecon, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply,
      integralNormalizedUUnit_inv_apply]
  all_goals
    simp [Matrix.GeneralLinearGroup.scalar, LaurentPowerMap.tUnit]

noncomputable def integralLaurentToBU : LU →ₐ[AU] BU where
  toRingHom := LaurentPolynomial.eval₂
    (integralChartUMap p hp five_le_p).toRingHom
    (integralTotalAUnit p hp five_le_p)
  commutes' r := by
    change LaurentPolynomial.eval₂
        (integralChartUMap p hp five_le_p).toRingHom
        (integralTotalAUnit p hp five_le_p)
        (LaurentPolynomial.C r) =
      integralChartUMap p hp five_le_p r
    exact LaurentPolynomial.eval₂_C
      (integralChartUMap p hp five_le_p).toRingHom
      (integralTotalAUnit p hp five_le_p) r

@[simp]
theorem integralLaurentToBU_C (r : AU) :
    integralLaurentToBU p hp five_le_p (LaurentPolynomial.C r) =
      integralChartUMap p hp five_le_p r := by
  change LaurentPolynomial.eval₂
      (integralChartUMap p hp five_le_p).toRingHom
      (integralTotalAUnit p hp five_le_p)
      (LaurentPolynomial.C r) =
    integralChartUMap p hp five_le_p r
  exact LaurentPolynomial.eval₂_C
    (integralChartUMap p hp five_le_p).toRingHom
    (integralTotalAUnit p hp five_le_p) r

@[simp]
theorem integralLaurentToBU_T :
    integralLaurentToBU p hp five_le_p (LaurentPolynomial.T 1) =
      (integralTotalAUnit p hp five_le_p : BU) := by
  change LaurentPolynomial.eval₂
      (integralChartUMap p hp five_le_p).toRingHom
      (integralTotalAUnit p hp five_le_p)
      (LaurentPolynomial.T 1) =
    (integralTotalAUnit p hp five_le_p : BU)
  simp

noncomputable def integralReconstructedUPoint : B →ₐ[O] LU :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) O
    (integralReconstructedUUnit p hp five_le_p)

theorem integralLaurentToBU_reconstructedUPoint :
    ((integralLaurentToBU p hp five_le_p).restrictScalars O).comp
        (integralReconstructedUPoint p hp five_le_p) =
      integralTotalAlgHom p hp five_le_p := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  rw [AlgHom.comp_apply, integralReconstructedUPoint,
    GeneralLinearCoordinate.pointOfMatrix_entry,
    integralReconstructedUUnit_apply]
  rw [map_mul]
  change integralLaurentToBU p hp five_le_p (LaurentPolynomial.T 1) *
      integralLaurentToBU p hp five_le_p
        (LaurentPolynomial.C
          (integralNormalizedU p hp five_le_p i j)) = _
  simp only [integralLaurentToBU_T, integralLaurentToBU_C]
  rw [integralChartUMap_normalizedU]
  change (integralTotalAUnit p hp five_le_p : BU) *
      ((↑((integralTotalAUnit p hp five_le_p)⁻¹) : BU) *
        algebraMap B BU (UG i j)) = algebraMap B BU (UG i j)
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem integralReconstructedUPoint_universalInverse (i j : Fin 2) :
    integralReconstructedUPoint p hp five_le_p ((UG⁻¹) i j) =
      (integralReconstructedUUnit p hp five_le_p)⁻¹ i j := by
  have hmap :
      Matrix.GeneralLinearGroup.map
          (integralReconstructedUPoint p hp five_le_p).toRingHom UG =
        integralReconstructedUUnit p hp five_le_p := by
    apply Matrix.GeneralLinearGroup.ext
    intro r s
    rw [Matrix.GeneralLinearGroup.map_apply,
      GeneralLinearCoordinate.universalMatrixUnit_apply]
    change integralReconstructedUPoint p hp five_le_p
        (GeneralLinearCoordinate.entry (Fin 2) O r s) =
      integralReconstructedUUnit p hp five_le_p r s
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
      (integralReconstructedUUnit p hp five_le_p) r s
  calc
    integralReconstructedUPoint p hp five_le_p ((UG⁻¹) i j) =
        Matrix.GeneralLinearGroup.map
          (integralReconstructedUPoint p hp five_le_p).toRingHom
            UG⁻¹ i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = (Matrix.GeneralLinearGroup.map
          (integralReconstructedUPoint p hp five_le_p).toRingHom UG)⁻¹
            i j := by
          rw [Matrix.GeneralLinearGroup.map_inv]
    _ = (integralReconstructedUUnit p hp five_le_p)⁻¹ i j := by
          rw [hmap]

theorem integralReconstructedUPoint_chartU :
    integralReconstructedUPoint p hp five_le_p
        (integralAdjointQuotientAlgHom p hp
          (integralChartU p hp five_le_p)) =
      LaurentPolynomial.C
        (algebraMap A AU (integralChartU p hp five_le_p)) := by
  change integralReconstructedUPoint p hp five_le_p
      (integralAdjointQuotient p hp
        (integralChartU p hp five_le_p)) = _
  rw [integralAdjointQuotient_integralChartU, map_mul]
  rw [show integralReconstructedUPoint p hp five_le_p (UG 0 0) =
      integralReconstructedUUnit p hp five_le_p 0 0 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
      (integralReconstructedUUnit p hp five_le_p) 0 0]
  rw [integralReconstructedUPoint_universalInverse]
  rw [integralReconstructedUUnit_apply,
    integralReconstructedUUnit_inv_apply]
  simp [integralNormalizedU, integralNormalizedUInv]

theorem integralReconstructedUPoint_chartU_isUnit :
    IsUnit (integralReconstructedUPoint p hp five_le_p
      (integralAdjointQuotientAlgHom p hp
        (integralChartU p hp five_le_p))) := by
  rw [integralReconstructedUPoint_chartU]
  exact IsUnit.map LaurentPolynomial.C
    (IsLocalization.Away.algebraMap_isUnit
      (integralChartU p hp five_le_p))

noncomputable def integralBUToLaurentO : BU →ₐ[O] LU :=
  IsLocalization.liftAlgHom
    (M := Submonoid.powers
      (integralAdjointQuotientAlgHom p hp
        (integralChartU p hp five_le_p)))
    (f := integralReconstructedUPoint p hp five_le_p) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (integralReconstructedUPoint_chartU_isUnit
        p hp five_le_p).pow n)

@[simp]
theorem integralBUToLaurentO_algebraMap (x : B) :
    integralBUToLaurentO p hp five_le_p (algebraMap B BU x) =
      integralReconstructedUPoint p hp five_le_p x := by
  exact IsLocalization.lift_eq _ x

theorem integralLaurentToBU_comp_integralBUToLaurentO :
    ((integralLaurentToBU p hp five_le_p).restrictScalars O).comp
        (integralBUToLaurentO p hp five_le_p) =
      AlgHom.id O BU := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers
      (integralAdjointQuotientAlgHom p hp
        (integralChartU p hp five_le_p)))
  apply AlgHom.ext
  intro x
  change integralLaurentToBU p hp five_le_p
      (integralBUToLaurentO p hp five_le_p (algebraMap B BU x)) =
    algebraMap B BU x
  rw [integralBUToLaurentO_algebraMap]
  exact congrArg (fun f : B →ₐ[O] BU => f x)
    (integralLaurentToBU_reconstructedUPoint p hp five_le_p)

theorem integralScalar_conjugate
    {R : Type*} [CommRing R] (u : Rˣ) (X : GL2Adjoint.sl2 R) :
    GL2Adjoint.conjugate
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) X = X := by
  apply Subtype.ext
  change Matrix.diagonal (fun _ => (u : R)) * X.1 *
      Matrix.diagonal (fun _ => (↑(u⁻¹) : R)) = X.1
  rw [← Matrix.smul_eq_diagonal_mul]
  rw [← Matrix.smul_eq_mul_diagonal]
  simp [smul_smul]

theorem integralRepresentation_scalar
    {R : Type*} [CommRing R] (u : Rˣ) :
    GL2Adjoint.representation R
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [GL2Adjoint.representation_apply_eq_coord,
    integralScalar_conjugate]
  rw [LinearEquiv.apply_symm_apply]
  classical
  by_cases hij : i = j
  · subst j
    simp [Pi.single]
  · simp [Pi.single, hij]

noncomputable def integralTotalUniversalMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) BU :=
  Matrix.GeneralLinearGroup.map (algebraMap B BU) UG

theorem integralMap_normalizedUUnit :
    Matrix.GeneralLinearGroup.map
        (integralChartUMap p hp five_le_p).toRingHom
        (integralNormalizedUUnit p hp five_le_p) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
          (integralTotalAUnit p hp five_le_p)⁻¹ *
        integralTotalUniversalMatrixUnit p hp five_le_p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    integralNormalizedUUnit_apply]
  change integralChartUMap p hp five_le_p
      (integralNormalizedU p hp five_le_p i j) = _
  rw [integralChartUMap_normalizedU]
  fin_cases i <;> fin_cases j <;>
    simp [integralTotalUniversalMatrixUnit,
      Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def integralAdjointImageMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 3) A :=
  GeneralLinearCoordinate.matrixUnitOfPoint (Fin 3) O
    (integralAdjointKernel p hp).mkAlgHom

@[simp]
theorem integralAdjointImageMatrixUnit_apply (i j : Fin 3) :
    integralAdjointImageMatrixUnit p hp i j =
      integralAdjointEntry p hp i j := by
  rw [integralAdjointImageMatrixUnit,
    GeneralLinearCoordinate.matrixUnitOfPoint_apply]
  rfl

noncomputable def integralLocalizedAdjointMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 3) AU :=
  Matrix.GeneralLinearGroup.map (algebraMap A AU)
    (integralAdjointImageMatrixUnit p hp)

@[simp]
theorem integralLocalizedAdjointMatrixUnit_apply (i j : Fin 3) :
    integralLocalizedAdjointMatrixUnit p hp five_le_p i j =
      algebraMap A AU (integralAdjointEntry p hp i j) := by
  rw [integralLocalizedAdjointMatrixUnit,
    Matrix.GeneralLinearGroup.map_apply,
    integralAdjointImageMatrixUnit_apply]

theorem integralNormalizedUUnit_representation :
    GL2Adjoint.representation AU
        (integralNormalizedUUnit p hp five_le_p) =
      integralLocalizedAdjointMatrixUnit p hp five_le_p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply integralChartUMap_injective p hp five_le_p
  calc
    integralChartUMap p hp five_le_p
        (GL2Adjoint.representation AU
          (integralNormalizedUUnit p hp five_le_p) i j) =
      Matrix.GeneralLinearGroup.map
        (integralChartUMap p hp five_le_p).toRingHom
        (GL2Adjoint.representation AU
          (integralNormalizedUUnit p hp five_le_p)) i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = GL2Adjoint.representation BU
        (Matrix.GeneralLinearGroup.map
          (integralChartUMap p hp five_le_p).toRingHom
          (integralNormalizedUUnit p hp five_le_p)) i j := by
          rw [GL2Adjoint.representation_map]
    _ = GL2Adjoint.representation BU
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (integralTotalAUnit p hp five_le_p)⁻¹ *
          integralTotalUniversalMatrixUnit p hp five_le_p) i j := by
          rw [integralMap_normalizedUUnit]
    _ = (GL2Adjoint.representation BU
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (integralTotalAUnit p hp five_le_p)⁻¹) *
        GL2Adjoint.representation BU
          (integralTotalUniversalMatrixUnit p hp five_le_p)) i j := by
          rw [map_mul]
    _ = GL2Adjoint.representation BU
        (integralTotalUniversalMatrixUnit p hp five_le_p) i j := by
          rw [integralRepresentation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map (algebraMap B BU)
        (universalAdjointMatrix O) i j := by
          rw [integralTotalUniversalMatrixUnit,
            GL2Adjoint.representation_map]
          rfl
    _ = integralTotalAlgHom p hp five_le_p
        (universalAdjointMatrix O i j) := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = integralChartUMap p hp five_le_p
        (algebraMap A AU (integralAdjointEntry p hp i j)) := by
          rw [integralChartUMap_adjointEntry]
    _ = integralChartUMap p hp five_le_p
        (integralLocalizedAdjointMatrixUnit p hp five_le_p i j) := by
          rw [integralLocalizedAdjointMatrixUnit_apply]

theorem integralReconstructedUUnit_representation :
    GL2Adjoint.representation LU
        (integralReconstructedUUnit p hp five_le_p) =
      Matrix.GeneralLinearGroup.map LaurentPolynomial.C
        (integralLocalizedAdjointMatrixUnit p hp five_le_p) := by
  calc
    GL2Adjoint.representation LU
        (integralReconstructedUUnit p hp five_le_p) =
      GL2Adjoint.representation LU
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (LaurentPowerMap.tUnit AU) *
          Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            (integralNormalizedUUnit p hp five_le_p)) := rfl
    _ = GL2Adjoint.representation LU
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (LaurentPowerMap.tUnit AU)) *
        GL2Adjoint.representation LU
          (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
            (integralNormalizedUUnit p hp five_le_p)) := by
          rw [map_mul]
    _ = GL2Adjoint.representation LU
        (Matrix.GeneralLinearGroup.map LaurentPolynomial.C
          (integralNormalizedUUnit p hp five_le_p)) := by
          rw [integralRepresentation_scalar, one_mul]
    _ = Matrix.GeneralLinearGroup.map LaurentPolynomial.C
        (GL2Adjoint.representation AU
          (integralNormalizedUUnit p hp five_le_p)) := by
          rw [GL2Adjoint.representation_map]
    _ = _ := by rw [integralNormalizedUUnit_representation]

theorem integralReconstructedUPoint_universalMatrixUnit :
    Matrix.GeneralLinearGroup.map
        (integralReconstructedUPoint p hp five_le_p).toRingHom UG =
      integralReconstructedUUnit p hp five_le_p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change integralReconstructedUPoint p hp five_le_p
      (GeneralLinearCoordinate.entry (Fin 2) O i j) =
    integralReconstructedUUnit p hp five_le_p i j
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
    (integralReconstructedUUnit p hp five_le_p) i j

theorem integralReconstructedUPoint_universalAdjointMatrix
    (i j : Fin 3) :
    integralReconstructedUPoint p hp five_le_p
        (universalAdjointMatrix O i j) =
      GL2Adjoint.representation LU
        (integralReconstructedUUnit p hp five_le_p) i j := by
  calc
    integralReconstructedUPoint p hp five_le_p
        (universalAdjointMatrix O i j) =
      Matrix.GeneralLinearGroup.map
        (integralReconstructedUPoint p hp five_le_p).toRingHom
        (universalAdjointMatrix O) i j := by
          rw [Matrix.GeneralLinearGroup.map_apply]
          rfl
    _ = GL2Adjoint.representation LU
        (Matrix.GeneralLinearGroup.map
          (integralReconstructedUPoint p hp five_le_p).toRingHom UG)
          i j := by
          rw [GL2Adjoint.representation_map]
          rfl
    _ = _ := by
          rw [integralReconstructedUPoint_universalMatrixUnit]

noncomputable def integralReconstructedAdjointAlgHom : A →ₐ[O] LU :=
  (integralReconstructedUPoint p hp five_le_p).comp
    (integralAdjointQuotientAlgHom p hp)

noncomputable def integralLocalizedCoefficientAlgHom : A →ₐ[O] LU :=
  (IsScalarTower.toAlgHom O AU LU).comp
    (IsScalarTower.toAlgHom O A AU)

theorem integralReconstructedAdjointAlgHom_eq_localizedCoefficient :
    integralReconstructedAdjointAlgHom p hp five_le_p =
      integralLocalizedCoefficientAlgHom p hp five_le_p := by
  have hcomp :
      (integralReconstructedAdjointAlgHom p hp five_le_p).comp
          (integralAdjointKernel p hp).mkAlgHom =
        (integralLocalizedCoefficientAlgHom p hp five_le_p).comp
          (integralAdjointKernel p hp).mkAlgHom := by
    apply GeneralLinearCoordinate.algHom_ext_entry
    intro i j
    change integralReconstructedUPoint p hp five_le_p
        (integralAdjointQuotient p hp
          ((integralAdjointKernel p hp).mkAlgHom
            (GeneralLinearCoordinate.entry (Fin 3) O i j))) =
      LaurentPolynomial.C
        (algebraMap A AU
          ((integralAdjointKernel p hp).mkAlgHom
            (GeneralLinearCoordinate.entry (Fin 3) O i j)))
    change integralReconstructedUPoint p hp five_le_p
        (integralAdjointQuotient p hp
          (integralAdjointEntry p hp i j)) =
      LaurentPolynomial.C
        (algebraMap A AU (integralAdjointEntry p hp i j))
    rw [integralAdjointQuotient_integralAdjointEntry,
      integralReconstructedUPoint_universalAdjointMatrix,
      integralReconstructedUUnit_representation,
      Matrix.GeneralLinearGroup.map_apply,
      integralLocalizedAdjointMatrixUnit_apply]
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (integralAdjointKernel p hp).mkAlgHom_surjective x
  exact congrArg
    (fun f : GeneralLinearCoordinate.Coordinate (Fin 3) O →ₐ[O] LU => f y)
    hcomp

theorem integralBUToLaurentO_chartUMap_algebraMap (x : A) :
    integralBUToLaurentO p hp five_le_p
        (integralChartUMap p hp five_le_p (algebraMap A AU x)) =
      LaurentPolynomial.C (algebraMap A AU x) := by
  rw [integralChartUMap_algebraMap,
    integralBUToLaurentO_algebraMap]
  exact congrArg (fun f : A →ₐ[O] LU => f x)
    (integralReconstructedAdjointAlgHom_eq_localizedCoefficient
      p hp five_le_p)

theorem integralBUToLaurentO_comp_integralChartUMap :
    (integralBUToLaurentO p hp five_le_p).comp
        (integralChartUMap p hp five_le_p) =
      IsScalarTower.toAlgHom O AU LU := by
  apply IsLocalization.algHom_ext
    (Submonoid.powers (integralChartU p hp five_le_p))
  apply AlgHom.ext
  intro x
  change integralBUToLaurentO p hp five_le_p
      (integralChartUMap p hp five_le_p (algebraMap A AU x)) =
    LaurentPolynomial.C (algebraMap A AU x)
  exact integralBUToLaurentO_chartUMap_algebraMap p hp five_le_p x

noncomputable def integralBUToLaurent : BU →ₐ[AU] LU where
  toRingHom := (integralBUToLaurentO p hp five_le_p).toRingHom
  commutes' r := by
    change integralBUToLaurentO p hp five_le_p
        (integralChartUMap p hp five_le_p r) =
      LaurentPolynomial.C r
    exact congrArg (fun f : AU →ₐ[O] LU => f r)
      (integralBUToLaurentO_comp_integralChartUMap
        p hp five_le_p)

@[simp]
theorem integralBUToLaurent_algebraMap (x : B) :
    integralBUToLaurent p hp five_le_p (algebraMap B BU x) =
      integralReconstructedUPoint p hp five_le_p x :=
  integralBUToLaurentO_algebraMap p hp five_le_p x

theorem integralBUToLaurent_totalAUnit :
    integralBUToLaurent p hp five_le_p
        (integralTotalAUnit p hp five_le_p : BU) =
      LaurentPolynomial.T 1 := by
  rw [integralTotalAUnit_val,
    integralBUToLaurent_algebraMap]
  rw [show integralReconstructedUPoint p hp five_le_p (UG 0 0) =
      integralReconstructedUUnit p hp five_le_p 0 0 by
    rw [GeneralLinearCoordinate.universalMatrixUnit_apply]
    exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) O
      (integralReconstructedUUnit p hp five_le_p) 0 0]
  rw [integralReconstructedUUnit_apply]
  simp [integralNormalizedU]

theorem integralBUToLaurent_comp_integralLaurentToBU :
    (integralBUToLaurent p hp five_le_p).comp
        (integralLaurentToBU p hp five_le_p) =
      AlgHom.id AU LU := by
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
  change integralBUToLaurent p hp five_le_p
      (integralLaurentToBU p hp five_le_p
        (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1
  rw [integralLaurentToBU_T,
    integralBUToLaurent_totalAUnit]

theorem integralLaurentToBU_comp_integralBUToLaurent :
    (integralLaurentToBU p hp five_le_p).comp
        (integralBUToLaurent p hp five_le_p) =
      AlgHom.id AU BU := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : BU →ₐ[O] BU => f x)
    (integralLaurentToBU_comp_integralBUToLaurentO
      p hp five_le_p)

noncomputable def integralChartUAlgEquiv : LU ≃ₐ[AU] BU where
  toFun := integralLaurentToBU p hp five_le_p
  invFun := integralBUToLaurent p hp five_le_p
  left_inv x := congrArg (fun f : LU →ₐ[AU] LU => f x)
    (integralBUToLaurent_comp_integralLaurentToBU p hp five_le_p)
  right_inv x := congrArg (fun f : BU →ₐ[AU] BU => f x)
    (integralLaurentToBU_comp_integralBUToLaurent p hp five_le_p)
  map_mul' := map_mul (integralLaurentToBU p hp five_le_p)
  map_add' := map_add (integralLaurentToBU p hp five_le_p)
  map_smul' := map_smul (integralLaurentToBU p hp five_le_p)

theorem integralChartU_faithfullyFlat :
    Module.FaithfullyFlat AU BU := by
  -- Mathlib v4.34: Laurent polynomials are a structure, so go through the coefficient equivalence.
  haveI : Module.FaithfullyFlat AU (ℤ →₀ AU) :=
    Module.FaithfullyFlat.finsupp (R := AU) ℤ
  letI : Module.FaithfullyFlat AU LU :=
    Module.FaithfullyFlat.of_linearEquiv AU (ℤ →₀ AU)
      (AddMonoidAlgebra.coeffLinearEquiv AU (S := AU) (M := ℤ))
  exact Module.FaithfullyFlat.of_linearEquiv AU LU
    (integralChartUAlgEquiv p hp five_le_p).symm.toLinearEquiv

noncomputable local instance integralAdjointQuotientAlgebraProbe :
    Algebra A B :=
  (integralAdjointQuotientAlgHom p hp).toRingHom.toAlgebra

local instance integralAdjointQuotientScalarTowerProbe :
    IsScalarTower O A B :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((integralAdjointQuotientAlgHom p hp).commutes r).symm

local notation "TBU" => AU ⊗[A] B

noncomputable local instance integralTensorURightAlgebraProbe :
    Algebra B TBU := Algebra.TensorProduct.rightAlgebra

noncomputable def integralTensorUToBUAlgEquiv : TBU ≃ₐ[B] BU :=
  IsLocalization.Away.tensorRightEquiv B
    (integralChartU p hp five_le_p) AU

theorem integralTensorUToBUAlgEquiv_algebraMap_AU (r : AU) :
    integralTensorUToBUAlgEquiv p hp five_le_p
        (algebraMap AU TBU r) =
      integralChartUMap p hp five_le_p r := by
  let f : AU →+* BU :=
    (integralTensorUToBUAlgEquiv p hp five_le_p).toRingEquiv.toRingHom.comp
      (algebraMap AU TBU)
  have hf : f = (integralChartUMap p hp five_le_p).toRingHom := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (integralChartU p hp five_le_p))
    ext x
    change integralTensorUToBUAlgEquiv p hp five_le_p
        (algebraMap AU TBU (algebraMap A AU x)) =
      integralChartUMap p hp five_le_p (algebraMap A AU x)
    calc
      integralTensorUToBUAlgEquiv p hp five_le_p
          (algebraMap AU TBU (algebraMap A AU x)) =
        integralTensorUToBUAlgEquiv p hp five_le_p
          (algebraMap B TBU (integralAdjointQuotientAlgHom p hp x)) := by
            congr 1
            change (algebraMap A AU x) ⊗ₜ[A] (1 : B) =
              (1 : AU) ⊗ₜ[A] algebraMap A B x
            rw [Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      _ = algebraMap B BU (integralAdjointQuotientAlgHom p hp x) :=
        (integralTensorUToBUAlgEquiv p hp five_le_p).commutes _
      _ = integralChartUMap p hp five_le_p (algebraMap A AU x) :=
        (integralChartUMap_algebraMap p hp five_le_p x).symm
  exact congrArg (fun h : AU →+* BU => h r) hf

noncomputable def integralTensorUToBULinearEquiv :
    TBU ≃ₗ[AU] BU where
  toFun := integralTensorUToBUAlgEquiv p hp five_le_p
  invFun := (integralTensorUToBUAlgEquiv p hp five_le_p).symm
  left_inv := (integralTensorUToBUAlgEquiv p hp five_le_p).left_inv
  right_inv := (integralTensorUToBUAlgEquiv p hp five_le_p).right_inv
  map_add' := map_add (integralTensorUToBUAlgEquiv p hp five_le_p)
  map_smul' r x := by
    rw [RingHom.id_apply]
    change integralTensorUToBUAlgEquiv p hp five_le_p (r • x) =
      r • integralTensorUToBUAlgEquiv p hp five_le_p x
    rw [show r • x = algebraMap AU TBU r * x by
      exact Algebra.smul_def r x]
    rw [show r • integralTensorUToBUAlgEquiv p hp five_le_p x =
        algebraMap AU BU r *
          integralTensorUToBUAlgEquiv p hp five_le_p x by
      exact Algebra.smul_def r
        (integralTensorUToBUAlgEquiv p hp five_le_p x)]
    rw [map_mul, integralTensorUToBUAlgEquiv_algebraMap_AU]
    rfl

theorem integralChartU_baseChange_faithfullyFlat :
    Module.FaithfullyFlat AU TBU := by
  letI : Module.FaithfullyFlat AU BU :=
    integralChartU_faithfullyFlat p hp five_le_p
  exact Module.FaithfullyFlat.of_linearEquiv AU BU
    (integralTensorUToBULinearEquiv p hp five_le_p)

end IntegralChartU

end GL2AdjointIntegralModel
end VasiuICM
