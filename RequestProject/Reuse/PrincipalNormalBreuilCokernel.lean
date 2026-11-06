import RequestProject.Reuse.PrincipalNormalBreuilPair
import RequestProject.Reuse.PrincipalNormalQuotient

/-! UNCOMPILED: actual produced Breuil-pair cokernel and literal class readback. -/
noncomputable section
namespace VasiuICM
universe uA uL uT uI

theorem principalNormalOperators_exists_breuilPair_cokernel :
    ∀ (A : Type uA) (L : Type uL) (T : Type uT)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type uI) (b : Module.Basis ι A (L × T)) [Finite ι],
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    let U := principalNormalRepresentationLinearEquiv A L T E σ hE O b
    ∃ (φ : (L × T) →ₗ[A] ringHomTensorCarrier A A σ (L × T))
      (ψ : ringHomTensorCarrier A A σ (L × T) →ₗ[A] (L × T)),
      ψ.comp φ = E • (LinearMap.id : (L × T) →ₗ[A] (L × T)) ∧
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
        ringHomTensorCarrier A A σ (L × T)) ∧
      Function.Injective φ ∧
      (∀ z : ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ, E • z = 0) ∧
      (∀ q : LinearMap.range (principalNormalMap A L T E),
        φ ((principalNormalCoordinateEquiv A L T E hE).symm q) = U.symm q.val) ∧
      ∃ C : (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) ≃ₗ[A] QuotSMulTop E T,
        ∀ z : ringHomTensorCarrier A A σ (L × T),
          C (Submodule.Quotient.mk z) =
            (Submodule.Quotient.mk (U z).2 : QuotSMulTop E T) := by
  intro A L T _ _ _ _ _ E σ hE O ι b _
  letI := ringHomTensorAddCommGroup A A σ (L × T)
  letI := ringHomTensorTargetModule A A σ (L × T)
  intro U
  obtain ⟨φ, ψ, hψφ, hφψ, hinj, htor, hQ⟩ :=
    principalNormalOperators_exists_breuilPair A L T E σ hE O ι b
  have hUφ : ∀ z, U (φ z) = principalNormalMap A L T E z := by
    intro z
    have h := hQ (principalNormalCoordinateEquiv A L T E hE z)
    rw [LinearEquiv.symm_apply_apply] at h
    apply_fun U at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h
  have hmap : (LinearMap.range φ).map U.toLinearMap =
      LinearMap.range (principalNormalMap A L T E) := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hv
      obtain ⟨z, rfl⟩ := hw
      exact ⟨z, (hUφ z).symm.trans hwv⟩
    · rintro ⟨z, rfl⟩
      apply Submodule.mem_map.mpr
      exact ⟨φ z, ⟨z, rfl⟩, hUφ z⟩
  let C := (Submodule.Quotient.equiv (LinearMap.range φ)
    (LinearMap.range (principalNormalMap A L T E)) U hmap).trans
    (principalNormalQuotientEquiv A L T E)
  refine ⟨φ, ψ, hψφ, hφψ, hinj, htor, hQ, C, ?_⟩
  intro z
  rfl

end VasiuICM
#print axioms VasiuICM.principalNormalOperators_exists_breuilPair_cokernel
