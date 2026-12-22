import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished

namespace VasiuICM
open Polynomial
variable {A : Type*} [CommRing A] [Nontrivial A]

theorem polynomial_X_sub_C_distinguished (I : Ideal A) (a : A) (ha : a ∈ I) :
    (X - C a : Polynomial A).IsDistinguishedAt I := by
  refine ⟨⟨?_⟩, monic_X_sub_C a⟩
  intro n hn
  have hn0 : n = 0 := by
    have hn1 : n < 1 := by simpa only [natDegree_X_sub_C] using! hn
    omega
  subst n
  simpa only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] using! I.neg_mem ha

end VasiuICM
