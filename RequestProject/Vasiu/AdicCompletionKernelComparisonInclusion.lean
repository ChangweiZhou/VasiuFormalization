import RequestProject.Vasiu.AdicCompletionKernelEquivReadback

/-! Canonical inclusion readback for a completion/kernel comparison
transported through specified native homology kernel equivalences. -/
noncomputable section
universe u
namespace VasiuICM
variable {R M V H L : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H]

theorem adicCompletionKernelComparison_inclusion (I : Ideal R) (g : M →ₗ[R] V)
    [AddCommGroup L] [Module (AdicCompletion I R) L]
    (e : H ≃ₗ[R] LinearMap.ker g)
    (E : L ≃ₗ[AdicCompletion I R] LinearMap.ker (AdicCompletion.map I g))
    (k : AdicCompletion I (LinearMap.ker g) ≃ₗ[AdicCompletion I R]
      LinearMap.ker (AdicCompletion.map I g))
    (hk : ∀ x, (k x).val = AdicCompletion.map I (LinearMap.ker g).subtype x) :
    (LinearMap.ker (AdicCompletion.map I g)).subtype.comp
      (E.toLinearMap.comp (((AdicCompletion.congr I e).trans k).trans E.symm).toLinearMap) =
      AdicCompletion.map I ((LinearMap.ker g).subtype.comp e.toLinearMap) := by
  apply LinearMap.ext
  intro x
  change (E (E.symm (k ((AdicCompletion.congr I e) x)))).val = _
  rw [LinearEquiv.apply_symm_apply, hk]
  exact AdicCompletion.map_comp_apply I e.toLinearMap (LinearMap.ker g).subtype x

end VasiuICM
#print axioms VasiuICM.adicCompletionKernelComparison_inclusion
