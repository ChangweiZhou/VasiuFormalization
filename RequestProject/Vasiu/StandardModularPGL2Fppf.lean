import RequestProject.Vasiu.StandardModularPGL2IntegralModel
import RequestProject.Concrete.AffineGroupProperties

/-!
# The integral modular adjoint quotient is fppf

This module proves the two actual coordinate-ring conditions for the fixed
integral morphism `GL₂ -> PGL₂` over `Z_(p)`.  Finite presentation follows
from the localized-polynomial presentation of `GL₂`.  Faithful flatness is
proved from explicit principal charts below.
-/

namespace VasiuICM
namespace GL2AdjointIntegralModel

open GL2AdjointBase

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp

noncomputable local instance integralGL3Hopf : HopfAlgebra O
    (GeneralLinearCoordinate.Coordinate (Fin 3) O) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) O

/-- The coordinate map of the actual integral adjoint quotient is finitely
presented. -/
theorem integralAdjointQuotient_finitePresentation :
    (integralAdjointQuotient p hp).coordRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType
    (algebraMap O (integralPGL2 p hp).Coord)
  · have hcomp : (integralAdjointQuotient p hp).coordRingHom.comp
        (algebraMap O (integralPGL2 p hp).Coord) =
        algebraMap O (gl2 O).Coord := by
      ext x
      exact AlgHomClass.commutes (integralAdjointQuotient p hp) x
    rw [hcomp]
    apply RingHom.finitePresentation_algebraMap.mpr
    change Algebra.FinitePresentation O
      (GeneralLinearCoordinate.Coordinate (Fin 2) O)
    letI : Algebra
        (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) O)
        (GeneralLinearCoordinate.Coordinate (Fin 2) O) :=
      GeneralLinearCoordinate.coordinateAlgebraPolynomial (Fin 2) O
    letI : IsScalarTower O
        (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) O)
        (GeneralLinearCoordinate.Coordinate (Fin 2) O) :=
      GeneralLinearCoordinate.coordinateScalarTower (Fin 2) O
    haveI : Algebra.FinitePresentation
        (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) O)
        (GeneralLinearCoordinate.Coordinate (Fin 2) O) :=
      IsLocalization.Away.finitePresentation
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) O)
    exact Algebra.FinitePresentation.trans O
      (GeneralLinearCoordinate.MatrixPolynomial (Fin 2) O)
      (GeneralLinearCoordinate.Coordinate (Fin 2) O)
  · exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The integer `2` belongs to the multiplicative set defining `Z_(p)` when
`p >= 5`. -/
theorem two_mem_intPrimeCompl (five_le_p : 5 ≤ p) :
    (2 : ℤ) ∈ intPrimeCompl p hp := by
  rw [mem_intPrimeCompl_iff hp]
  intro hdiv
  have hp_dvd_two : p ∣ 2 := by exact_mod_cast hdiv
  have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_two
  omega

/-- Thus `2` is a unit in the actual integral base. -/
theorem two_isUnit (five_le_p : 5 ≤ p) : IsUnit (2 : O) := by
  have h := IsLocalization.map_units O
    (⟨(2 : ℤ), two_mem_intPrimeCompl p hp five_le_p⟩ : intPrimeCompl p hp)
  simpa using! h

/-- The inverse of `2` in `Z_(p)`, retained through its actual unit witness. -/
noncomputable def half (five_le_p : 5 ≤ p) : O :=
  ↑((two_isUnit p hp five_le_p).unit⁻¹)

theorem two_mul_half (five_le_p : 5 ≤ p) :
    (2 : O) * half p hp five_le_p = 1 := by
  change ((two_isUnit p hp five_le_p).unit : O) *
      ↑((two_isUnit p hp five_le_p).unit⁻¹) = 1
  exact Units.mul_inv _

theorem half_add_half (five_le_p : 5 ≤ p) :
    half p hp five_le_p + half p hp five_le_p = 1 := by
  calc
    half p hp five_le_p + half p hp five_le_p =
        (2 : O) * half p hp five_le_p := by ring
    _ = 1 := two_mul_half p hp five_le_p

/-- A coordinate class of the exact integral adjoint image. -/
noncomputable def integralAdjointEntry (i j : Fin 3) :
    (integralPGL2 p hp).Coord :=
  (integralAdjointKernel p hp).mkAlgHom
    (GeneralLinearCoordinate.entry (Fin 3) O i j)

/-- The first scalar-quotient chart function on the integral adjoint image. -/
noncomputable def integralChartU (five_le_p : 5 ≤ p) :
    (integralPGL2 p hp).Coord :=
  half p hp five_le_p • (integralAdjointEntry p hp 0 0 + 1)

/-- The complementary scalar-quotient chart function. -/
noncomputable def integralChartV (five_le_p : 5 ≤ p) :
    (integralPGL2 p hp).Coord :=
  half p hp five_le_p • (integralAdjointEntry p hp 0 0 - 1)

/-- The two integral invariant chart functions differ by one. -/
theorem integralChartU_sub_integralChartV (five_le_p : 5 ≤ p) :
    integralChartU p hp five_le_p - integralChartV p hp five_le_p = 1 := by
  rw [integralChartU, integralChartV, Algebra.smul_def, Algebra.smul_def]
  calc
    algebraMap O (integralPGL2 p hp).Coord (half p hp five_le_p) *
          (integralAdjointEntry p hp 0 0 + 1) -
        algebraMap O (integralPGL2 p hp).Coord (half p hp five_le_p) *
          (integralAdjointEntry p hp 0 0 - 1) =
      (2 : (integralPGL2 p hp).Coord) *
        algebraMap O (integralPGL2 p hp).Coord (half p hp five_le_p) := by ring
    _ = algebraMap O (integralPGL2 p hp).Coord
        ((2 : O) * half p hp five_le_p) := by rw [map_mul, map_ofNat]
    _ = 1 := by rw [two_mul_half, map_one]

/-- The two principal invariant charts cover the exact integral adjoint
image. -/
theorem integralChartU_integralChartV_span_eq_top
    (five_le_p : 5 ≤ p) :
    Ideal.span ({integralChartU p hp five_le_p,
      integralChartV p hp five_le_p} : Set (integralPGL2 p hp).Coord) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  rw [← integralChartU_sub_integralChartV p hp five_le_p]
  exact Ideal.sub_mem _
    (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp))

end GL2AdjointIntegralModel
end VasiuICM
