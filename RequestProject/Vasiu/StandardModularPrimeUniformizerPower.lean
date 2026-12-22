import RequestProject.Vasiu.StandardModularPrimeArithmetic

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing
variable (p : ℕ) (hp : p.Prime)

theorem modularBasePrime_prime_not_mem_maximal_sq :
    (p : (basePrime p hp).localRing) ∉
      maximalIdeal (basePrime p hp).localRing ^ 2 := by
  intro hm
  rw [modularBasePrime_maximalIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  have hd : (p : IntLocalizedAt p hp) ^ 2 ∣ p := by
    simpa only [map_pow, map_natCast] using! map_dvd (modularBasePrimeRingEquiv p hp) hm
  apply intLocalizedAt_prime_not_mem_maximal_sq p hp
  rw [intLocalizedAt_maximalIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hd

theorem modularBasePrime_prime_not_mem_maximal_pow :
    (p : (basePrime p hp).localRing) ∉
      maximalIdeal (basePrime p hp).localRing ^ p := by
  intro hm
  exact modularBasePrime_prime_not_mem_maximal_sq p hp
    (Ideal.pow_le_pow_right hp.two_le hm)

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrime_prime_not_mem_maximal_sq
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrime_prime_not_mem_maximal_pow
