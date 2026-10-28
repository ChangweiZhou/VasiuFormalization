import RequestProject.Vasiu.AdicCompletionEquivFactor
import RequestProject.Vasiu.OrderedLaurentCompletedOneChartH0

/-! Readback receivers with the literal kernel type fixed syntactically. -/
noncomputable section
universe u
namespace VasiuICM
variable {R A M V : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

theorem adicCompletion_kernel_equiv_symm_factor (I : Ideal R) (g : M →ₗ[R] V)
    (e : A ≃ₗ[R] LinearMap.ker g) (x : AdicCompletion I (LinearMap.ker g)) :
    AdicCompletion.map I ((LinearMap.ker g).subtype.comp e.toLinearMap)
      ((AdicCompletion.congr I e).symm x) = AdicCompletion.map I (LinearMap.ker g).subtype x :=
  adicCompletion_equiv_symm_factor I e (LinearMap.ker g).subtype _ rfl x

@[simp] theorem linearKernelEquivOfZero_symm_val (g : M →ₗ[R] V) (hg : g = 0) (x : M) :
    ((linearKernelEquivOfZero g hg).symm x).val = x :=
  (linearKernelEquivOfZero g hg).apply_symm_apply x

end VasiuICM
#print axioms VasiuICM.adicCompletion_kernel_equiv_symm_factor
