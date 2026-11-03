import RequestProject.Reuse.LinearDistinguishedPolynomial
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Polynomial.Quotient

noncomputable section
namespace VasiuICM
variable {A : Type*} [CommRing A] [Nontrivial A]
variable (I : Ideal A) [IsAdicComplete I A] (a : A) (ha : a ∈ I)

def powerSeriesLinearQuotientEquiv :
    (PowerSeries A ⧸ Ideal.span {((Polynomial.X - Polynomial.C a : Polynomial A) : PowerSeries A)}) ≃ₐ[A] A :=
  (polynomial_X_sub_C_distinguished I a ha).algEquivQuotient.symm.trans
    (Polynomial.quotientSpanXSubCAlgEquiv a)

theorem powerSeriesLinearQuotientEquiv_polynomial (P : Polynomial A) :
    powerSeriesLinearQuotientEquiv I a ha (Ideal.Quotient.mk _ (P : PowerSeries A)) = P.eval a := by
  let H := polynomial_X_sub_C_distinguished I a ha
  have hmap : H.algEquivQuotient (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (P : PowerSeries A) := rfl
  change Polynomial.quotientSpanXSubCAlgEquiv a
    (H.algEquivQuotient.symm (Ideal.Quotient.mk _ (P : PowerSeries A))) = P.eval a
  rw [← hmap, H.algEquivQuotient.symm_apply_apply]
  exact Polynomial.quotientSpanXSubCAlgEquiv_mk a P

theorem powerSeriesLinearQuotient_relation :
    (((Polynomial.X - Polynomial.C a : Polynomial A) : PowerSeries A)) =
      PowerSeries.X - PowerSeries.C a := by simp

end VasiuICM
