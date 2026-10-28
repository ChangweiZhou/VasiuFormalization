import RequestProject.Vasiu.AdicCompletionKernelEquivReadback

noncomputable section
universe u
namespace VasiuICM
variable {R M V : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

theorem adicCompletion_zeroKernel_comparison_val (I : Ideal R) (g : M →ₗ[R] V) (hg : g = 0)
    (hcg : AdicCompletion.map I g = 0) (x : AdicCompletion I (LinearMap.ker g)) :
    (((AdicCompletion.congr I (linearKernelEquivOfZero g hg)).trans
      (linearKernelEquivOfZero (AdicCompletion.map I g) hcg).symm) x).val =
      AdicCompletion.map I (LinearMap.ker g).subtype x := by
  exact linearKernelEquivOfZero_symm_val (AdicCompletion.map I g) hcg
    (AdicCompletion.map I (LinearMap.ker g).subtype x)

end VasiuICM
#print axioms VasiuICM.adicCompletion_zeroKernel_comparison_val
