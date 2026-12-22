import RequestProject.Vasiu.ModularPrimeBaseResidueCharacteristic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The actual rational prime vanishes in the actual residue field of the
modular reflex-prime local ring. No supplied residue-characteristic hypothesis. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularIntegralComponentBase

theorem modularBase_prime_not_isUnit (p : ℕ) (hp : p.Prime) :
    ¬ IsUnit (p : (basePrime p hp).localRing) := by
  intro hu
  have h := hu.map (modularBasePrimeRingEquiv p hp).toMonoidHom
  have hh : IsUnit ((algebraMap ℤ (IntLocalizedAt p hp)) (p : ℤ)) := by
    simpa using! h
  have hm := (IsLocalization.AtPrime.isUnit_to_map_iff
    (IntLocalizedAt p hp) (intPrimeIdeal p hp) (p : ℤ)).mp hh
  rw [← intPrimeCompl_eq_primeCompl p hp] at hm
  exact hm (dvd_refl (p : ℤ))

theorem modularBase_residue_prime_eq_zero (p : ℕ) (hp : p.Prime) :
    (p : IsLocalRing.ResidueField ((basePrime p hp).localRing)) = 0 := by
  have hm : (p : (basePrime p hp).localRing) ∈
      IsLocalRing.maximalIdeal ((basePrime p hp).localRing) := by
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact modularBase_prime_not_isUnit p hp
  have hz := (IsLocalRing.residue_eq_zero_iff
    (p : (basePrime p hp).localRing)).mpr hm
  simpa only [map_natCast] using! hz

end VasiuICM
#print axioms VasiuICM.modularBase_prime_not_isUnit
#print axioms VasiuICM.modularBase_residue_prime_eq_zero
