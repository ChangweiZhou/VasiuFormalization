import RequestProject.Vasiu.ActualModularPolynomialLocalRegularPair
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
example
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (q : Ideal (Polynomial (basePrime p hp).localRing)) [q.IsPrime]
    (hpq : (p : Polynomial (basePrime p hp).localRing) ∈ q)
    (hq : q.height = 2) :
    ∃ f : Polynomial (basePrime p hp).localRing,
      q = Ideal.span {(p : Polynomial (basePrime p hp).localRing), f} ∧
      maximalIdeal (Localization.AtPrime q) = Ideal.span
        {(p : Localization.AtPrime q), algebraMap _ (Localization.AtPrime q) f} ∧
      IsSMulRegular (Localization.AtPrime q) (p : Localization.AtPrime q) ∧
      IsSMulRegular (QuotSMulTop (p : Localization.AtPrime q) (Localization.AtPrime q))
        (algebraMap _ (Localization.AtPrime q) f) := actualModularPolynomialLocal_exists_regular_pair p hp h5 q hpq hq
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomialLocal_exists_regular_pair
