import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
open TensorProduct
variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
variable (r : R) (hsurj : Function.Surjective (algebraMap R K))
  (hker : RingHom.ker (algebraMap R K) = Ideal.span {r})
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- The actual coefficient reduction equivalence, with its R-algebra structure. -/
def principalReductionAlgEquiv : (R ⧸ Ideal.span {r}) ≃ₐ[R] K :=
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)
  AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl)

theorem principalReductionAlgEquiv_mk (a : R) :
    principalReductionAlgEquiv R K r hsurj hker (Ideal.Quotient.mk _ a) =
      algebraMap R K a := rfl

/-- Literal M/rM identified with scalar extension along the proved reduction map. -/
def principalReductionScalarExtension : QuotSMulTop r M ≃ₗ[R] K ⊗[R] M :=
  (QuotSMulTop.equivQuotTensor r M).trans
    ((principalReductionAlgEquiv R K r hsurj hker).toLinearEquiv.rTensor M)

theorem principalReductionScalarExtension_mk (m : M) :
    principalReductionScalarExtension R K r hsurj hker M (Submodule.Quotient.mk m) =
      (1 : K) ⊗ₜ[R] m := by
  simp [principalReductionScalarExtension, QuotSMulTop.equivQuotTensor,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk, principalReductionAlgEquiv]

include hsurj hker in
theorem principalReductionScalarExtension_subsingleton
    (h : Subsingleton (K ⊗[R] M)) : Subsingleton (QuotSMulTop r M) := by
  letI := h
  exact (principalReductionScalarExtension R K r hsurj hker M).injective.subsingleton
end VasiuICM
#print axioms VasiuICM.principalReductionAlgEquiv
#print axioms VasiuICM.principalReductionAlgEquiv_mk
#print axioms VasiuICM.principalReductionScalarExtension
#print axioms VasiuICM.principalReductionScalarExtension_mk
#print axioms VasiuICM.principalReductionScalarExtension_subsingleton
