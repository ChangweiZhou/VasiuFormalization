import RequestProject.Vasiu.RationalAwayIntegralPowerSeparation
import RequestProject.Vasiu.RationalAwayIntegralResidueKernel
import RequestProject.Vasiu.ModularCoordinateUnitIndexConverse
import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels

/-! Separation using actual ORIGINAL arithmetic indices 3*q^k. This is only
injectivity of scalar residue data; no inverse-limit surjectivity is claimed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

def originalAwaySeparationIndex (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (v : RationalAwayFromPPlaces p) (k : ℕ) :
    ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing) := by
  let q := Rat.HeightOneSpectrum.primesEquiv v.val
  have hpos : 0 < q.val^k := pow_pos q.property.pos k
  have h3p : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
  let c : ModularPrincipalLevelIndex p :=
    ⟨3*q.val^k,by
      constructor
      · omega
      · exact h3p.mul_left ((rationalAwayPlace_prime_coprime p hp v).pow_left k)⟩
  exact ⟨arithmeticPrincipalDrinfeldLevel p hp c,by change 3 ∣ 3*q.val^k; exact dvd_mul_right _ _⟩

@[simp] theorem originalAwaySeparationIndex_val (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (v : RationalAwayFromPPlaces p) (k : ℕ) :
    (originalAwaySeparationIndex p hp hp5 v k).val.val =
      3*(Rat.HeightOneSpectrum.primesEquiv v.val).val^k := rfl

theorem originalArithmetic_residues_separate (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (x y : RationalAwayFromPIntegralProduct p)
    (h : ∀ i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing),
      rationalAwayIntegralResidue p hp i.val.val (by have := i.val.two_le; omega)
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) x =
      rationalAwayIntegralResidue p hp i.val.val (by have := i.val.two_le; omega)
        (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) y) : x = y := by
  apply sub_eq_zero.mp
  apply rationalAwayIntegral_power_divisibility_separated p (x-y)
  intro v k
  let i := originalAwaySeparationIndex p hp hp5 v k
  have hz : rationalAwayIntegralResidue p hp i.val.val
      (by have := i.val.two_le; omega)
      (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) (x-y) = 0 := by
    rw [map_sub,h i,sub_self]
  exact (rationalAwayIntegralResidue_eq_zero_iff_dvd p hp i.val.val
    (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) (x-y)).mp hz

end VasiuICM
#print axioms VasiuICM.originalAwaySeparationIndex
#print axioms VasiuICM.originalArithmetic_residues_separate
