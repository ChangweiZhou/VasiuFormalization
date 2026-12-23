import Mathlib.Algebra.Module.Submodule.Pointwise
import RequestProject.Vasiu.ActualModularPolynomialGenerators
import RequestProject.Vasiu.DVRPolynomialPrimeClassification
import RequestProject.Reuse.RegularPairSyzygy

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

noncomputable section
open scoped Pointwise
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial

/-- Literal p and a produced polynomial form a regular pair at a height-two special prime. -/
theorem actualModularPolynomial_exists_regular_pair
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
        (Polynomial (basePrime p hp).localRing)) f := by
  let O := (basePrime p hp).localRing
  letI := modularBasePrime_discreteValuationRing p hp
  letI := modularBasePrime_charZero p hp
  let F : O[X] →+* (ResidueField O)[X] := Polynomial.mapRingHom (residue O)
  have hm : maximalIdeal O = Ideal.span {(p : O)} := modularBasePrime_maximalIdeal p hp
  have hker : RingHom.ker F = Ideal.span {(p : O[X])} := by
    simp only [F, Polynomial.ker_mapRingHom, ker_residue, hm,
      Ideal.map_span, Set.image_singleton, map_natCast, Polynomial.C_eq_natCast]
  have hmq : (maximalIdeal O).map Polynomial.C ≤ q := by
    rw [hm, Ideal.map_span, Set.image_singleton, map_natCast]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hpq
  obtain ⟨f, hf⟩ := actualModularPolynomial_exists_prime_generators p hp q hmq
  have hf0 : F f ≠ 0 := by
    intro hz
    have hfmem : f ∈ Ideal.span {(p : O[X])} := by
      rw [← hker]
      exact hz
    have he : q = (maximalIdeal O).map Polynomial.C := by
      rw [hf, Ideal.span_insert, sup_eq_left.mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr hfmem)]
      simp only [hm, Ideal.map_span, Set.image_singleton]
      congr 2
    have hh : q.height = 1 := by
      rw [he, Polynomial.height_map_C]
      exact IsPrincipalIdealRing.height_eq_one_of_isMaximal
        (maximalIdeal O) (IsDiscreteValuationRing.not_isField O)
    have : (2 : ℕ∞) = 1 := hq.symm.trans hh
    exact (by decide : (2 : ℕ∞) ≠ 1) this
  have hk : (RingHom.ker F : Submodule O[X] O[X]) =
      (p : O[X]) • (⊤ : Submodule O[X] O[X]) := by
    rw [hker]
    ext z
    rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
    simp only [Submodule.mem_top, true_and, smul_eq_mul]
    exact exists_congr (fun c => eq_comm)
  have hreg : IsSMulRegular O[X] (p : O[X]) := by
    intro a b hab
    change (p : O[X]) * a = (p : O[X]) * b at hab
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : O[X]) ≠ 0) hab
  refine ⟨f, hf, hf0, hreg, ?_⟩
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ f).mpr
  intro z hz
  rw [← hk] at hz ⊢
  change F (f * z) = 0 at hz
  change F z = 0
  rw [map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hf0
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularPolynomial_exists_regular_pair
