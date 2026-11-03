import RequestProject.Concrete.LocalizedIntegerUniformizerPower
set_option autoImplicit false
namespace VasiuICM
open IsLocalRing

theorem literalPrimeArithmetic (p : ℕ) (hp : p.Prime) :
    CharZero (IntLocalizedAt p hp) ∧
    IsDiscreteValuationRing (IntLocalizedAt p hp) ∧
    CharP (ResidueField (IntLocalizedAt p hp)) p ∧
    maximalIdeal (IntLocalizedAt p hp) = Ideal.span {(p : IntLocalizedAt p hp)} ∧
    (p : IntLocalizedAt p hp) ∉ (maximalIdeal (IntLocalizedAt p hp)) ^ p :=
  ⟨intLocalizedAt_charZero p hp, intLocalizedAt_discreteValuationRing p hp,
    intLocalizedAt_residue_charP p hp, intLocalizedAt_maximalIdeal p hp,
    intLocalizedAt_prime_not_mem_maximal_pow p hp⟩

theorem literalPrimeTwo_not_mem :
    (2 : IntLocalizedAt 2 Nat.prime_two) ∉ (maximalIdeal (IntLocalizedAt 2 Nat.prime_two)) ^ 2 :=
  intLocalizedAt_prime_not_mem_maximal_pow 2 Nat.prime_two

theorem literalPrimeThree_not_mem :
    (3 : IntLocalizedAt 3 Nat.prime_three) ∉ (maximalIdeal (IntLocalizedAt 3 Nat.prime_three)) ^ 3 :=
  intLocalizedAt_prime_not_mem_maximal_pow 3 Nat.prime_three
end VasiuICM
#print axioms VasiuICM.literalPrimeArithmetic
#print axioms VasiuICM.literalPrimeTwo_not_mem
#print axioms VasiuICM.literalPrimeThree_not_mem
