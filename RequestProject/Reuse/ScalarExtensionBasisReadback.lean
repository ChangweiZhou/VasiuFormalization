import RequestProject.Reuse.ScalarExtensionBasisComparison

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {ι : Type*} (b : Module.Basis ι A M) (c : Module.Basis ι B N)
  (r : M →ₛₗ[f] N) (hr : ∀ i, r (b i) = c i)

include hr in
theorem ringHomTensorBasesEquiv_tmul_readback (s : B) (v : M) :
    ringHomTensorBasesEquiv A B f M N b c (ringHomTensorTmul A B f M s v) = s • r v := by
  letI := ringHomTensorAddCommGroup A B f M
  letI := ringHomTensorTargetModule A B f M
  letI := f.toAlgebra
  have he : (ringHomTensorBasesEquiv A B f M N b c).toLinearMap =
      ringHomTensorLinearization A B f M N r := by
    apply (b.baseChange B).ext
    intro i
    rw [Module.Basis.baseChange_apply]
    change ringHomTensorBasesEquiv A B f M N b c (ringHomTensorTmul A B f M 1 (b i)) =
      ringHomTensorLinearization A B f M N r (ringHomTensorTmul A B f M 1 (b i))
    rw [ringHomTensorBasesEquiv_basis, ringHomTensorLinearization_tmul, one_smul, hr]
  exact (LinearMap.congr_fun he (ringHomTensorTmul A B f M s v)).trans
    (ringHomTensorLinearization_tmul A B f M N r s v)

end VasiuICM
