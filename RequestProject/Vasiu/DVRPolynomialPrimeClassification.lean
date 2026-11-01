import RequestProject.Vasiu.DVRPolynomialClosedFibreRegularity

/-! Exhaustive prime classification for the polynomial line over a DVR,
using its actual residue-polynomial map. -/
noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem dvrPolynomial_prime_contraction
    (q : Ideal O[X]) [q.IsPrime] :
    q.comap Polynomial.C = ⊥ ∨ q.comap Polynomial.C = maximalIdeal O := by
  by_cases h : q.comap Polynomial.C = ⊥
  · exact Or.inl h
  · exact Or.inr (IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal h))

/-- A prime on the closed fibre is either its generic point or a closed point. -/
theorem dvrPolynomial_closedFibre_prime_cases
    (q : Ideal O[X]) [q.IsPrime] [q.LiesOver (maximalIdeal O)] :
    q = (maximalIdeal O).map Polynomial.C ∨ q.IsMaximal := by
  let F : O[X] →+* (ResidueField O)[X] := Polynomial.mapRingHom (residue O)
  have hF : Function.Surjective F := Polynomial.map_surjective _ residue_surjective
  have hker : RingHom.ker F = (maximalIdeal O).map Polynomial.C := by
    simp only [F, Polynomial.ker_mapRingHom, ker_residue]
  have hkq : RingHom.ker F ≤ q := by
    rw [hker]
    apply Ideal.map_le_iff_le_comap.mpr
    exact le_of_eq (Ideal.LiesOver.over (P := q) (p := maximalIdeal O))
  letI : (q.map F).IsPrime := Ideal.map_isPrime_of_surjective hF hkq
  by_cases hzero : q.map F = ⊥
  · apply Or.inl
    rw [← hker]
    exact le_antisymm ((Ideal.map_eq_bot_iff_le_ker F).mp hzero) hkq
  · apply Or.inr
    letI : (q.map F).IsMaximal := IsPrime.to_maximal_ideal hzero
    have hmax : ((q.map F).comap F).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective F hF
    have hcomap : (q.map F).comap F = q := by
      rw [Ideal.comap_map_of_surjective' F hF, sup_eq_left.mpr hkq]
    exact hcomap ▸ hmax

/-- All primes on the special fibre satisfy the numerical criterion. -/
theorem dvrPolynomial_allClosedFibre_generator_height_eq
    (q : Ideal O[X]) [q.IsPrime] [q.LiesOver (maximalIdeal O)] :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime q)).height := by
  obtain hq | hq := dvrPolynomial_closedFibre_prime_cases O q
  · exact dvrPolynomial_verticalGenericPoint_generator_height_eq O q hq
  · letI : q.IsMaximal := hq
    exact dvrPolynomial_closedFibre_generator_height_eq O q

end VasiuICM
#print axioms VasiuICM.dvrPolynomial_prime_contraction
#print axioms VasiuICM.dvrPolynomial_closedFibre_prime_cases
#print axioms VasiuICM.dvrPolynomial_allClosedFibre_generator_height_eq
