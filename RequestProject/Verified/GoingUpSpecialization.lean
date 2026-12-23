import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Going up along a specialization
-/

namespace VasiuICM.Verified

/-- **Going up along a specialization (standard integral going-up theorem).**
A prime `q` over `p` extends to a prime `q'` over every specialization `r` of
`p`.  The result explicitly returns inclusion, primality, and contraction. -/
theorem exists_prime_over_specialization
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B]
    {p r : Ideal A} [p.IsPrime] [r.IsPrime]
    (hpr : p ≤ r) (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap A B) = p) :
    ∃ q' : Ideal B, q ≤ q' ∧ q'.IsPrime ∧
      q'.comap (algebraMap A B) = r := by
  exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime r q
    (by change q.comap (algebraMap A B) ≤ r; rw [hq]; exact hpr)

end VasiuICM.Verified
