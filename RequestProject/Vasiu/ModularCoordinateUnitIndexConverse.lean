import RequestProject.Vasiu.ModularPrimeBaseResiduePrimeZero
import RequestProject.Vasiu.ModularPrimeUnitDrinfeldIndex
import RequestProject.Vasiu.IntegralLevelThreeGeometricEvaluation
import Mathlib.FieldTheory.AlgebraicClosure

/-! The converse arithmetic index theorem for the ORIGINAL coefficient ring.
An actual geometric evaluation above the actual residue field detects that a
unit integer cannot be divisible by p. No faithful-flatness/reflection premise
or supplied special-fibre point is used. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve

theorem modularCoordinate_coprime_of_natCast_isUnit (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (n : ℕ)
    (hn : IsUnit (n : CoordinateRing ((basePrime p hp).localRing))) : Nat.Coprime n p := by
  let F := IsLocalRing.ResidueField ((basePrime p hp).localRing)
  let K := AlgebraicClosure F
  let f : (basePrime p hp).localRing →+* K :=
    (algebraMap F K).comp (IsLocalRing.residue ((basePrime p hp).localRing))
  letI : Algebra ((basePrime p hp).localRing) K := f.toAlgebra
  have h3 : (3 : K) ≠ 0 := (modularBase_field_two_three_ne_zero p hp hp5 f).2
  have hn0 : (n : K) ≠ 0 :=
    coordinate_natCast_unit_geometric_ne_zero ((basePrime p hp).localRing) K h3 n hn
  have hp0 : (p : K) = 0 := by
    have hh := congrArg (algebraMap F K) (modularBase_residue_prime_eq_zero p hp)
    simpa only [map_natCast,map_zero] using! hh
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨d,rfl⟩
  exact hn0 (by
    first
      | simp only [Nat.cast_mul,hp0,zero_mul]
      | (rw [Nat.cast_mul, hp0, zero_mul])
      | (push_cast; simp [hp0])
      | simp [hp0]
      | exact (Nat.cast_mul p d).trans (mul_eq_zero_of_left hp0 _)
      | (erw [Nat.cast_mul]; exact mul_eq_zero_of_left hp0 _)
      | exact (by rw [Nat.cast_mul]; exact mul_eq_zero_of_left hp0 _ : ((p * d : ℕ) : K) = 0))

theorem modularCoordinate_natCast_isUnit_iff_coprime (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (n : ℕ) :
    IsUnit (n : CoordinateRing ((basePrime p hp).localRing)) ↔ Nat.Coprime n p :=
  ⟨modularCoordinate_coprime_of_natCast_isUnit p hp hp5 n,
    modularCoordinate_natCast_isUnit_of_coprime p hp n⟩

theorem originalArithmeticUnitDrinfeldLevel_coprime (p : ℕ) (hp : p.Prime)
    (hp5 : 5 ≤ p) (i : UnitDrinfeldLevel ((basePrime p hp).localRing)) :
    Nat.Coprime i.val p :=
  modularCoordinate_coprime_of_natCast_isUnit p hp hp5 i.val i.isUnit

end VasiuICM
#print axioms VasiuICM.modularCoordinate_coprime_of_natCast_isUnit
#print axioms VasiuICM.modularCoordinate_natCast_isUnit_iff_coprime
#print axioms VasiuICM.originalArithmeticUnitDrinfeldLevel_coprime
