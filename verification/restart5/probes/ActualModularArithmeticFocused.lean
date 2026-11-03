import RequestProject.Vasiu.StandardModularPrimeUniformizerPower

namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing

theorem actualModularArithmetic (p : ℕ) (hp : p.Prime) :
    CharZero (basePrime p hp).localRing ∧
    IsDiscreteValuationRing (basePrime p hp).localRing ∧
    CharP (ResidueField (basePrime p hp).localRing) p ∧
    maximalIdeal (basePrime p hp).localRing = Ideal.span {(p : (basePrime p hp).localRing)} ∧
    (p : (basePrime p hp).localRing) ∉ maximalIdeal (basePrime p hp).localRing ^ p :=
  ⟨modularBasePrime_charZero p hp, modularBasePrime_discreteValuationRing p hp,
    modularBasePrime_residue_charP p hp, modularBasePrime_maximalIdeal p hp,
    modularBasePrime_prime_not_mem_maximal_pow p hp⟩

theorem actualModularArithmetic_two :
    (2 : (basePrime 2 Nat.prime_two).localRing) ∉
      maximalIdeal (basePrime 2 Nat.prime_two).localRing ^ 2 :=
  modularBasePrime_prime_not_mem_maximal_pow 2 Nat.prime_two
theorem actualModularArithmetic_three :
    (3 : (basePrime 3 Nat.prime_three).localRing) ∉
      maximalIdeal (basePrime 3 Nat.prime_three).localRing ^ 3 :=
  modularBasePrime_prime_not_mem_maximal_pow 3 Nat.prime_three

theorem actualModularPrime_cast_readback (p : ℕ) (hp : p.Prime) :
    modularBasePrimeRingEquiv p hp (p : (basePrime p hp).localRing) =
      (p : IntLocalizedAt p hp) := map_natCast _ _
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularArithmetic
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularArithmetic_two
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularArithmetic_three
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPrime_cast_readback
