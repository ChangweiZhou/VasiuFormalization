import RequestProject.Reuse.RingHomTensorSemilinearExt

/-! UNCOMPILED inverse native-tensor pair comparison. The forward squares are
inputs supplied by the checked actual round trip; inverse squares are proved. -/
noncomputable section
namespace VasiuICM
universe uA uV uQ

theorem breuilPair_inverseComparison :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A)
      (V : Type uV) [AddCommGroup V] [Module A V]
      (Q : Type uQ) [AddCommGroup Q] [Module A Q]
      (a : V ≃ₗ[A] Q),
    letI := ringHomTensorAddCommGroup A A σ V
    letI := ringHomTensorTargetModule A A σ V
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φV : V →ₗ[A] ringHomTensorCarrier A A σ V)
      (ψV : ringHomTensorCarrier A A σ V →ₗ[A] V)
      (φQ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (ψQ : ringHomTensorCarrier A A σ Q →ₗ[A] Q),
    let aσ := ringHomTensorMap A A σ V Q a.toLinearMap
    let bσ := ringHomTensorMap A A σ Q V a.symm.toLinearMap
    (∀ v, aσ (φV v) = φQ (a v)) →
    (∀ z, a (ψV z) = ψQ (aσ z)) →
      bσ.comp aσ = LinearMap.id ∧ aσ.comp bσ = LinearMap.id ∧
      (∀ q, bσ (φQ q) = φV (a.symm q)) ∧
      (∀ z, a.symm (ψQ z) = ψV (bσ z)) := by
  intro A _ σ V _ _ Q _ _ a
  letI := ringHomTensorAddCommGroup A A σ V
  letI := ringHomTensorTargetModule A A σ V
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φV ψV φQ ψQ aσ bσ hφ hψ
  have hba : bσ.comp aσ = LinearMap.id := by
    apply ringHomTensorSemilinear_ext_tmul_one A A σ V (ringHomTensorCarrier A A σ V) (RingHom.id A)
    intro v
    change ringHomTensorMap A A σ Q V a.symm.toLinearMap
      (ringHomTensorMap A A σ V Q a.toLinearMap (ringHomTensorTmul A A σ V 1 v)) = _
    rw [ringHomTensorMap_tmul, ringHomTensorMap_tmul]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
  have hab : aσ.comp bσ = LinearMap.id := by
    apply ringHomTensorSemilinear_ext_tmul_one A A σ Q (ringHomTensorCarrier A A σ Q) (RingHom.id A)
    intro q
    change ringHomTensorMap A A σ V Q a.toLinearMap
      (ringHomTensorMap A A σ Q V a.symm.toLinearMap (ringHomTensorTmul A A σ Q 1 q)) = _
    rw [ringHomTensorMap_tmul, ringHomTensorMap_tmul]
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
  have hba_apply (z) : bσ (aσ z) = z := LinearMap.congr_fun hba z
  have hab_apply (z) : aσ (bσ z) = z := LinearMap.congr_fun hab z
  refine ⟨hba,hab,?_,?_⟩
  · intro q
    have h := congrArg bσ (hφ (a.symm q))
    rw [hba_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  · intro z
    apply a.injective
    rw [LinearEquiv.apply_symm_apply, hψ, hab_apply]

end VasiuICM
#print axioms VasiuICM.breuilPair_inverseComparison
