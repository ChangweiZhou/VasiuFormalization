import RequestProject.Vasiu.ActualModularPolynomialRegularPair
noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
example
    (p : ℕ) (hp : p.Prime) (_h5 : 5 ≤ p)
    (q : Ideal (Polynomial (basePrime p hp).localRing)) [q.IsPrime]
    (hpq : (p : Polynomial (basePrime p hp).localRing) ∈ q)
    (hq : q.height = 2) :
    ∃ f : Polynomial (basePrime p hp).localRing,
      q = Ideal.span {(p : Polynomial (basePrime p hp).localRing), f} ∧
      Polynomial.map (residue (basePrime p hp).localRing) f ≠ 0 ∧
      IsSMulRegular (Polynomial (basePrime p hp).localRing)
        (p : Polynomial (basePrime p hp).localRing) ∧
      IsSMulRegular (QuotSMulTop (p : Polynomial (basePrime p hp).localRing)
        (Polynomial (basePrime p hp).localRing)) f := actualModularPolynomial_exists_regular_pair p hp _h5 q hpq hq
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomial_exists_regular_pair
