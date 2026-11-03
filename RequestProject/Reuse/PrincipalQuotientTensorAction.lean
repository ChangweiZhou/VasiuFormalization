import RequestProject.Reuse.PrincipalNormalQuotientAction
import RequestProject.Reuse.ScalarExtensionAnnihilators
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace VasiuICM
open TensorProduct
open scoped Pointwise
variable (A T : Type*) [CommRing A] [AddCommGroup T] [Module A T] (E : A)

def principalQuotientTensorResidueEquiv :
    QuotSMulTop E T ≃ₗ[A ⧸ Ideal.span {E}] (A ⧸ Ideal.span {E}) ⊗[A] T := by
  refine { (QuotSMulTop.equivQuotTensor E T).toAddEquiv with map_smul' := ?_ }
  intro a q
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t,rfl⟩ := Submodule.mkQ_surjective (E • (⊤ : Submodule A T)) q
  change (1 : A ⧸ Ideal.span {E}) ⊗ₜ[A] (r • t) =
    Ideal.Quotient.mk (Ideal.span {E}) r • ((1 : A ⧸ Ideal.span {E}) ⊗ₜ[A] t)
  exact (scalarExtension_smul_tmul A (A ⧸ Ideal.span {E}) T r 1 t).symm

theorem principalQuotientTensorResidueEquiv_mk (t : T) :
    principalQuotientTensorResidueEquiv A T E (Submodule.Quotient.mk t) =
      (1 : A ⧸ Ideal.span {E}) ⊗ₜ[A] t := rfl

variable {ι : Type*} (b : Module.Basis ι A T)

def principalQuotientBasis : Module.Basis ι (A ⧸ Ideal.span {E}) (QuotSMulTop E T) :=
  (b.baseChange (A ⧸ Ideal.span {E})).map (principalQuotientTensorResidueEquiv A T E).symm

theorem principalQuotientBasis_apply (i : ι) :
    principalQuotientBasis A T E b i = (Submodule.Quotient.mk (b i) : QuotSMulTop E T) := by
  apply (principalQuotientTensorResidueEquiv A T E).injective
  simp only [principalQuotientBasis, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, Module.Basis.baseChange_apply,
    principalQuotientTensorResidueEquiv_mk]

end VasiuICM
