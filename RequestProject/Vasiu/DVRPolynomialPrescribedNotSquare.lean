import RequestProject.Vasiu.LocalSingleGeneratorNotSquare
import RequestProject.Vasiu.LocalTwoGeneratorsNotSquare
import RequestProject.Vasiu.DVRPolynomialPrimeClassification
import RequestProject.Vasiu.PolynomialPrescribedGenerator

noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem dvrPolynomial_prescribed_not_mem_local_square
    (r : O) (hr : maximalIdeal O = Ideal.span {r}) (hr0 : r ≠ 0)
    (q : Ideal O[X]) [q.IsPrime] :
    algebraMap O[X] (Localization.AtPrime q) (C r) ∉
      maximalIdeal (Localization.AtPrime q) ^ 2 := by
  obtain hq | hq := dvrPolynomial_prime_contraction O q
  · have hn : C r ∉ q := by
      intro h
      have hh : r ∈ q.comap C := h
      rw [hq] at hh
      exact hr0 hh
    have hu := IsLocalization.map_units (Localization.AtPrime q)
      (⟨C r, hn⟩ : q.primeCompl)
    intro h
    exact (mem_nonunits_iff.mp
      (show algebraMap O[X] (Localization.AtPrime q) (C r) ∈ maximalIdeal (Localization.AtPrime q)
        from Ideal.pow_le_self (I := maximalIdeal (Localization.AtPrime q)) (by decide : 2 ≠ 0) h)) hu
  · letI : q.LiesOver (maximalIdeal O) := ⟨hq.symm⟩
    obtain hv | hc := dvrPolynomial_closedFibre_prime_cases O q
    · have hm : maximalIdeal (Localization.AtPrime q) =
          Ideal.span {algebraMap O[X] (Localization.AtPrime q) (C r)} := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        have he := congrArg (Ideal.map (algebraMap O[X] (Localization.AtPrime q))) hv
        rw [hr, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at he
        exact he
      have hh : (maximalIdeal (Localization.AtPrime q)).height = 1 := by
        have h := IsLocalization.height_comap q.primeCompl
          (maximalIdeal (Localization.AtPrime q))
        rw [Localization.AtPrime.comap_maximalIdeal] at h
        rw [← h, hv, Polynomial.height_map_C]
        exact IsPrincipalIdealRing.height_eq_one_of_isMaximal
          (maximalIdeal O) (IsDiscreteValuationRing.not_isField O)
      exact local_single_generator_not_mem_square _ _ hm hh
    · letI : q.IsMaximal := hc
      have hmq : (maximalIdeal O).map C ≤ q :=
        Ideal.map_le_iff_le_comap.mpr (le_of_eq hq.symm)
      obtain ⟨f, hf⟩ := dvrPolynomial_exists_two_generators_prescribed O r hr q hmq
      have hm : maximalIdeal (Localization.AtPrime q) =
          Ideal.span {algebraMap O[X] (Localization.AtPrime q) (C r),
            algebraMap O[X] (Localization.AtPrime q) f} := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        have he := congrArg (Ideal.map (algebraMap O[X] (Localization.AtPrime q))) hf
        rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at he
        exact he
      have hh : (maximalIdeal (Localization.AtPrime q)).height = 2 := by
        have h := IsLocalization.height_comap q.primeCompl
          (maximalIdeal (Localization.AtPrime q))
        rw [Localization.AtPrime.comap_maximalIdeal] at h
        rw [← h, Polynomial.height_eq_height_add_one (maximalIdeal O) q,
          IsPrincipalIdealRing.height_eq_one_of_isMaximal
            (maximalIdeal O) (IsDiscreteValuationRing.not_isField O)]
        norm_num
      exact local_two_generators_not_mem_square _ _ _ hm hh
end VasiuICM
#print axioms VasiuICM.dvrPolynomial_prescribed_not_mem_local_square
