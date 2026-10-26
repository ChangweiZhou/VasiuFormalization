import RequestProject.Vasiu.PrincipalAugmentationJetAlgebraEquiv
import RequestProject.Vasiu.PrincipalAugmentationTaylorJets

/-! The actual jet algebra equivalence has the literal finite Taylor
polynomial as inverse image. Its evaluation formula is retained, not an
assumed completion or coordinate-invariance comparison. -/
noncomputable section
open scoped BigOperators
namespace VasiuICM

theorem jetAlgebraEquiv_symm_eq_taylorPolynomial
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
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ N})
        (∑ i : Fin N,
          Polynomial.C (principalAugmentationTaylorCoefficient σ ht hI (i : ℕ) x) *
            Polynomial.X ^ (i : ℕ)) := by
  apply E.injective
  rw [E.apply_symm_apply, hE]
  let e := principalAugmentationJetCoefficientsEquiv σ ht hI N
  have hcoeff := principalAugmentationJetCoefficientsEquiv_apply_mk_division
    σ ht hI N x
  have hs := e.symm_apply_apply
    (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ N) x)
  rw [show e (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ N) x) =
    (fun i : Fin N => principalAugmentationTaylorCoefficient σ ht hI (i : ℕ) x)
    from hcoeff] at hs
  rw [principalAugmentationJetCoefficientsEquiv_symm_apply] at hs
  simpa only [map_sum, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X] using hs.symm

end VasiuICM
#print axioms VasiuICM.jetAlgebraEquiv_symm_eq_taylorPolynomial
