import RequestProject.Vasiu.JetAlgebraEquivTaylorPolynomial
import RequestProject.Vasiu.PowerSeriesJetDerivative

/-! Exact finite Taylor truncation identifies the inverse of the produced
jet algebra equivalence, hence the actual one-extra-jet derivative. -/
noncomputable section
open scoped BigOperators
namespace VasiuICM
open PolynomialJet

theorem finiteTaylorPolynomial_eq_trunc
    {K C : Type*} [CommRing K] [CommRing C] [Algebra K C]
    (σ : C →ₐ[K] K) {t : C} (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (N : ℕ) (x : C) :
    (∑ i : Fin N,
      Polynomial.C (principalAugmentationTaylorCoefficient σ ht hI (i : ℕ) x) *
        Polynomial.X ^ (i : ℕ)) =
      PowerSeries.trunc N (principalAugmentationTaylor σ ht hI x) := by
  simp only [Polynomial.C_mul_X_pow_eq_monomial, PowerSeries.trunc_apply,
    ← Finset.range_eq_Ico, principalAugmentationTaylor_coeff]
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => Polynomial.monomial i
      (principalAugmentationTaylorCoefficient σ ht hI i x)) N

theorem jetAlgebraEquiv_symm_eq_powerSeriesJet
    (K C : Type*) [Field K] [CommRing C] [Algebra K C]
    (σ : C →ₐ[K] K) (t : C) (ht : t ∈ nonZeroDivisors C)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (N : ℕ)
    (E : (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) ≃ₐ[K]
      (C ⧸ (RingHom.ker σ.toRingHom) ^ N))
    (hE : ∀ p : Polynomial K,
      E (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ N}) p) =
        Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ N) (Polynomial.aeval t p))
    (x : C) :
    E.symm (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ N) x) =
      powerSeriesJet K N (principalAugmentationTaylor σ ht hI x) := by
  rw [jetAlgebraEquiv_symm_eq_taylorPolynomial K C σ t ht hI N E hE x,
    finiteTaylorPolynomial_eq_trunc]
  rfl

end VasiuICM
#print axioms VasiuICM.finiteTaylorPolynomial_eq_trunc
#print axioms VasiuICM.jetAlgebraEquiv_symm_eq_powerSeriesJet
