import RequestProject.Reuse.NativeTensorCokernelComparison

/-! Operator descent on the actual cokernel of a compatible Breuil-pair morphism.
The native tensor/cokernel comparison transports literal quotient maps.
No isogeny or p-power torsion conclusion is asserted. -/
noncomputable section
namespace VasiuICM
universe uA uQ0 uQ1

theorem breuilMorphism_exists_cokernelOperators :
    ∀ (A : Type uA) [CommRing A] (σ : A →+* A) (E : A)
      (Q0 : Type uQ0) (Q1 : Type uQ1)
      [AddCommGroup Q0] [Module A Q0] [AddCommGroup Q1] [Module A Q1],
    let T0 := ringHomTensorCarrier A A σ Q0
    let T1 := ringHomTensorCarrier A A σ Q1
    letI := ringHomTensorAddCommGroup A A σ Q0
    letI := ringHomTensorAddCommGroup A A σ Q1
    letI := ringHomTensorTargetModule A A σ Q0
    letI := ringHomTensorTargetModule A A σ Q1
    ∀ (φ0 : Q0 →ₗ[A] T0) (ψ0 : T0 →ₗ[A] Q0)
      (φ1 : Q1 →ₗ[A] T1) (ψ1 : T1 →ₗ[A] Q1)
      (g : Q0 →ₗ[A] Q1),
    (∀ z, φ0 (ψ0 z) = E • z) →
    (∀ z, φ1 (ψ1 z) = E • z) →
    Function.Injective φ1 →
    let gσ := ringHomTensorMap A A σ Q0 Q1 g
    (∀ q, gσ (φ0 q) = φ1 (g q)) →
    let M := Q1 ⧸ LinearMap.range g
    let N := T1 ⧸ LinearMap.range gσ
    letI := ringHomTensorAddCommGroup A A σ M
    letI := ringHomTensorTargetModule A A σ M
    (∀ z, g (ψ0 z) = ψ1 (gσ z)) ∧
    ∃ C : N ≃ₗ[A] ringHomTensorCarrier A A σ M,
    ∃ Φ : M →ₗ[A] ringHomTensorCarrier A A σ M,
    ∃ Ψ : ringHomTensorCarrier A A σ M →ₗ[A] M,
      (∀ z : T1, C (Submodule.Quotient.mk z) =
        ringHomTensorMap A A σ Q1 M (LinearMap.range g).mkQ z) ∧
      (∀ (a : A) (q : Q1),
        C (Submodule.Quotient.mk (ringHomTensorTmul A A σ Q1 a q)) =
          ringHomTensorTmul A A σ M a (Submodule.Quotient.mk q)) ∧
      (∀ q : Q1, Φ (Submodule.Quotient.mk q) = C (Submodule.Quotient.mk (φ1 q))) ∧
      (∀ z : T1, Ψ (C (Submodule.Quotient.mk z)) = Submodule.Quotient.mk (ψ1 z)) ∧
      Φ.comp Ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ M →ₗ[A] ringHomTensorCarrier A A σ M) ∧
      Ψ.comp Φ = E • (LinearMap.id : M →ₗ[A] M) := by
  intro A _ σ E Q0 Q1 _ _ _ _ T0 T1
  letI := ringHomTensorAddCommGroup A A σ Q0
  letI := ringHomTensorAddCommGroup A A σ Q1
  letI := ringHomTensorTargetModule A A σ Q0
  letI := ringHomTensorTargetModule A A σ Q1
  intro φ0 ψ0 φ1 ψ1 g hp0 hp1 hinj gσ hφ M N
  letI := ringHomTensorAddCommGroup A A σ M
  letI := ringHomTensorTargetModule A A σ M
  have hψ (z : T0) : g (ψ0 z) = ψ1 (gσ z) := by
    apply hinj
    rw [← hφ, hp0, map_smul, hp1]
  have hleft (q : Q1) : ψ1 (φ1 q) = E • q := by
    apply hinj
    rw [hp1, map_smul]
  have hφrange : LinearMap.range g ≤ (LinearMap.range gσ).comap φ1 := by
    rintro _ ⟨q, rfl⟩
    exact ⟨φ0 q, hφ q⟩
  have hψrange : LinearMap.range gσ ≤ (LinearMap.range g).comap ψ1 := by
    rintro _ ⟨z, rfl⟩
    exact ⟨ψ0 z, hψ z⟩
  let φQ : M →ₗ[A] N := (LinearMap.range g).mapQ (LinearMap.range gσ) φ1 hφrange
  let ψQ : N →ₗ[A] M := (LinearMap.range gσ).mapQ (LinearMap.range g) ψ1 hψrange
  obtain ⟨C, hC, hCpure, hCinv⟩ := ringHomTensor_exists_cokernelComparison A A σ Q0 Q1 g
  let Φ : M →ₗ[A] ringHomTensorCarrier A A σ M := C.toLinearMap.comp φQ
  let Ψ : ringHomTensorCarrier A A σ M →ₗ[A] M := ψQ.comp C.symm.toLinearMap
  have hΦ (q : Q1) : Φ (Submodule.Quotient.mk q) = C (Submodule.Quotient.mk (φ1 q)) := rfl
  have hΨ (z : T1) : Ψ (C (Submodule.Quotient.mk z)) = Submodule.Quotient.mk (ψ1 z) := by
    change ψQ (C.symm (C (Submodule.Quotient.mk z))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨hψ, C, Φ, Ψ, hC, hCpure, hΦ, hΨ, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := C.surjective x
    obtain ⟨z, rfl⟩ := (LinearMap.range gσ).mkQ_surjective y
    change Φ (Ψ (C (Submodule.Quotient.mk z))) = E • C (Submodule.Quotient.mk z)
    rw [hΨ, hΦ, hp1]
    exact (C.toLinearMap.comp (LinearMap.range gσ).mkQ).map_smul E z
  · apply LinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := (LinearMap.range g).mkQ_surjective x
    change Ψ (Φ (Submodule.Quotient.mk q)) = E • (Submodule.Quotient.mk q : M)
    rw [hΦ, hΨ, hleft]
    exact (LinearMap.range g).mkQ.map_smul E q

end VasiuICM
#print axioms VasiuICM.breuilMorphism_exists_cokernelOperators
