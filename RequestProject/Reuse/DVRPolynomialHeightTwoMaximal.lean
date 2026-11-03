import RequestProject.Vasiu.DVRPolynomialPrimeClassification

noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- A height-two prime over the closed fibre of the actual polynomial line is maximal. -/
theorem dvrPolynomial_height_two_isMaximal
    (q : Ideal O[X]) [q.IsPrime]
    (hmq : (maximalIdeal O).map Polynomial.C ≤ q) (hq : q.height = 2) :
    q.IsMaximal := by
  have hc : maximalIdeal O = q.comap Polynomial.C :=
    (inferInstance : (maximalIdeal O).IsMaximal).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.mp hmq)
  letI : q.LiesOver (maximalIdeal O) := ⟨hc⟩
  obtain hv | hmax := dvrPolynomial_closedFibre_prime_cases O q
  · have hh : q.height = 1 := by
      rw [hv, Polynomial.height_map_C]
      exact IsPrincipalIdealRing.height_eq_one_of_isMaximal
        (maximalIdeal O) (IsDiscreteValuationRing.not_isField O)
    exact False.elim ((by decide : (2 : ℕ∞) ≠ 1) (hq.symm.trans hh))
  · exact hmax
end VasiuICM
#print axioms VasiuICM.dvrPolynomial_height_two_isMaximal
