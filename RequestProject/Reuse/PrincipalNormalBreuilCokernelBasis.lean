import RequestProject.Reuse.PrincipalNormalBreuilCokernel
import RequestProject.Reuse.PrincipalNormalQuotientBasis

/-! UNCOMPILED: canonical residue action and basis on the actual produced cokernel. -/
noncomputable section
namespace VasiuICM
universe uA uL uT uI uK

theorem principalNormalOperators_exists_breuilPair_cokernel_basis :
    ∀ (A : Type uA) (L : Type uL) (T : Type uT)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type uI) (b : Module.Basis ι A (L × T)) [Finite ι]
      (κ : Type uK) (bT : Module.Basis κ A T) [Finite κ],
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    let U := principalNormalRepresentationLinearEquiv A L T E σ hE O b
    ∃ (φ : (L × T) →ₗ[A] ringHomTensorCarrier A A σ (L × T))
      (ψ : ringHomTensorCarrier A A σ (L × T) →ₗ[A] (L × T)),
      ψ.comp φ = E • (LinearMap.id : (L × T) →ₗ[A] (L × T)) ∧
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
        ringHomTensorCarrier A A σ (L × T)) ∧
      Function.Injective φ ∧
      (∀ q : LinearMap.range (principalNormalMap A L T E),
        φ ((principalNormalCoordinateEquiv A L T E hE).symm q) = U.symm q.val) ∧
      ∃ ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) E,
      letI := ht.module
      ∃ C : (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ)
        ≃ₗ[A ⧸ Ideal.span {E}] QuotSMulTop E T,
        (∀ z : ringHomTensorCarrier A A σ (L × T),
          C (Submodule.Quotient.mk z) =
            (Submodule.Quotient.mk (U z).2 : QuotSMulTop E T)) ∧
        ∃ β : Module.Basis κ (A ⧸ Ideal.span {E})
          (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ),
          (∀ i, β i = Submodule.Quotient.mk (U.symm (0, bT i))) ∧
          Module.Finite (A ⧸ Ideal.span {E})
            (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) ∧
          Module.Free (A ⧸ Ideal.span {E})
            (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) := by
  intro A L T _ _ _ _ _ E σ hE O ι b _ κ bT _
  letI := ringHomTensorAddCommGroup A A σ (L × T)
  letI := ringHomTensorTargetModule A A σ (L × T)
  intro U
  obtain ⟨φ, ψ, hψφ, hφψ, hinj, htor, hQ, C, hC⟩ :=
    principalNormalOperators_exists_breuilPair_cokernel A L T E σ hE O ι b
  have ht : Module.IsTorsionBy A
      (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ) E := htor
  refine ⟨φ, ψ, hψφ, hφψ, hinj, hQ, ht, ?_⟩
  letI := ht.module
  let Cbar : (ringHomTensorCarrier A A σ (L × T) ⧸ LinearMap.range φ)
      ≃ₗ[A ⧸ Ideal.span {E}] QuotSMulTop E T :=
    { C.toAddEquiv with
      map_smul' := by
        intro a z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change C (r • z) = r • C z
        exact C.map_smul r z }
  have hCbar : ∀ z : ringHomTensorCarrier A A σ (L × T),
      Cbar (Submodule.Quotient.mk z) =
        (Submodule.Quotient.mk (U z).2 : QuotSMulTop E T) := hC
  let β := (principalQuotientBasis A T E bT).map Cbar.symm
  refine ⟨Cbar, hCbar, β, ?_, Module.Finite.of_basis β, Module.Free.of_basis β⟩
  intro i
  apply Cbar.injective
  change Cbar (Cbar.symm (principalQuotientBasis A T E bT i)) =
    Cbar (Submodule.Quotient.mk (U.symm (0, bT i)))
  rw [LinearEquiv.apply_symm_apply, principalQuotientBasis_apply,
    hCbar, LinearEquiv.apply_symm_apply]

end VasiuICM
#print axioms VasiuICM.principalNormalOperators_exists_breuilPair_cokernel_basis
