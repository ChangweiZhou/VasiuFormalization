import RequestProject.Reuse.AnthropicDivisorProductAlgebra
import Mathlib.RingTheory.Ideal.Cotangent

/-! # The conormal generator of a regular principal ideal

The existing colon-ideal quotient calculation identifies the conormal module
of `(t)` with the quotient ring by `(t)`. The image of one is the literal
first-jet class of the regular parameter `t`.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {C : Type*} [CommRing C] {t : C}

theorem cotangentToQuotientSquare_equiv_symm (I : Ideal C) (x : I.cotangentIdeal) :
    I.cotangentToQuotientSquare (I.cotangentEquivIdeal.symm x) = x.1 :=
  congrArg Subtype.val (I.cotangentEquivIdeal.apply_symm_apply x)

def regularPrincipalConormalEquiv (ht : t ∈ nonZeroDivisors C) :
    (C ⧸ Ideal.span {t}) ≃ₗ[C] (Ideal.span {t}).Cotangent := by
  let I : Ideal C := Ideal.span {t}
  have hcolon : I = (I ^ 2).colon {t} := by
    simpa only [pow_two] using! (AnthropicDivisorSum.colon_span_singleton_mul ht I).symm
  let e : (C ⧸ I) ≃ₗ[C] ↥(Submodule.map (I ^ 2).mkQ I) :=
    (Submodule.quotEquivOfEq _ _ hcolon).trans
      (AnthropicDivisorSum.quotColonEquivMapSpan (I ^ 2) t)
  have hmap : Submodule.map (I ^ 2).mkQ I = I.cotangentIdeal.restrictScalars C := by
    ext x
    rfl
  exact e.trans ((LinearEquiv.ofEq _ _ hmap).trans I.cotangentEquivIdeal.symm)

theorem regularPrincipalConormalEquiv_apply_mk
    (ht : t ∈ nonZeroDivisors C) (x : C) :
    regularPrincipalConormalEquiv ht (Ideal.Quotient.mk (Ideal.span {t}) x) =
      (Ideal.span {t}).toCotangent
        ⟨x * t, (Ideal.span {t}).mul_mem_left x (Ideal.mem_span_singleton_self t)⟩ := by
  apply (Ideal.span {t}).cotangentEquivIdeal.injective
  apply Subtype.ext
  simp only [regularPrincipalConormalEquiv, LinearEquiv.trans_apply,
    Ideal.cotangentEquivIdeal_apply, Ideal.toCotangent_to_quotient_square]
  exact (cotangentToQuotientSquare_equiv_symm (Ideal.span {t}) _).trans (by rfl)

theorem regularPrincipalConormalEquiv_one (ht : t ∈ nonZeroDivisors C) :
    regularPrincipalConormalEquiv ht 1 =
      (Ideal.span {t}).toCotangent ⟨t, Ideal.mem_span_singleton_self t⟩ := by
  simpa only [map_one, one_mul] using! regularPrincipalConormalEquiv_apply_mk ht 1

end VasiuICM

#print axioms VasiuICM.regularPrincipalConormalEquiv
#print axioms VasiuICM.regularPrincipalConormalEquiv_one
