import RequestProject.Vasiu.StandardModularPrimeArithmetic
import Mathlib.Data.ZMod.QuotientRing

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing
variable (p : ℕ) (hp : p.Prime)

/-- The actual modular arithmetic base has its literal prime field as residue. -/
def modularBasePrime_residueEquivZMod : ResidueField (basePrime p hp).localRing ≃+* ZMod p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : (intPrimeIdeal p hp).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  exact (ResidueField.mapEquiv (modularBasePrimeRingEquiv p hp)).trans
    -- Mathlib Dec 2026: the integer actions in the equivalence's type are taken by unification,
    -- because instance search finds a different but equal integer action on the quotient.
    ((@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ (_) (_) (IsLocalization.AtPrime.equivQuotMaximalIdeal
      (intPrimeIdeal p hp) (IntLocalizedAt p hp))).symm.trans (Int.quotientSpanNatEquivZMod p))

theorem modularBasePrime_residue_finite : Finite (ResidueField (basePrime p hp).localRing) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.of_injective (modularBasePrime_residueEquivZMod p hp)
    (modularBasePrime_residueEquivZMod p hp).injective
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrime_residueEquivZMod
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrime_residue_finite
