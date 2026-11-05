import RequestProject.Reuse.WittFinTwoBreuilIsogenyCokernel
noncomputable section
namespace VasiuICM

example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q0 : Type*) (Q1 : Type*)
      [AddCommGroup Q0] [Module S Q0] [AddCommGroup Q1] [Module S Q1]
      (ι0 : Type*) (ι1 : Type*) [Finite ι0] [Finite ι1]
      (b0 : Module.Basis ι0 S Q0) (b1 : Module.Basis ι1 S Q1),
    let T0 := ringHomTensorCarrier S S σ Q0
    let T1 := ringHomTensorCarrier S S σ Q1
    letI := ringHomTensorAddCommGroup S S σ Q0
    letI := ringHomTensorAddCommGroup S S σ Q1
    letI := ringHomTensorTargetModule S S σ Q0
    letI := ringHomTensorTargetModule S S σ Q1
    ∀ (φ0 : Q0 →ₗ[S] T0) (φ1 : Q1 →ₗ[S] T1) (g : Q0 →ₗ[S] Q1),
    (∀ z : T0 ⧸ LinearMap.range φ0, E • z = 0) →
    (∀ z : T1 ⧸ LinearMap.range φ1, E • z = 0) →
    let gσ := ringHomTensorMap S S σ Q0 Q1 g
    (∀ q, gσ (φ0 q) = φ1 (g q)) →
    Function.Bijective (IsLocalizedModule.map (Submonoid.powers (p : S))
      (LocalizedModule.mkLinearMap (Submonoid.powers (p : S)) Q0)
      (LocalizedModule.mkLinearMap (Submonoid.powers (p : S)) Q1) g) →
    let M := Q1 ⧸ LinearMap.range g
    let N := T1 ⧸ LinearMap.range gσ
    letI := ringHomTensorAddCommGroup S S σ M
    letI := ringHomTensorTargetModule S S σ M
    Function.Injective g ∧
    Function.Exact g (LinearMap.range g).mkQ ∧
    Function.Surjective (LinearMap.range g).mkQ ∧
    Module.Finite S M ∧
    ∃ n : ℕ, Module.IsTorsionBy S M ((p : S) ^ n) ∧
    ∃ (ψ0 : T0 →ₗ[S] Q0) (ψ1 : T1 →ₗ[S] Q1),
      Function.Injective φ0 ∧ Function.Injective φ1 ∧
      φ0.comp ψ0 = E • (LinearMap.id : T0 →ₗ[S] T0) ∧
      ψ0.comp φ0 = E • (LinearMap.id : Q0 →ₗ[S] Q0) ∧
      φ1.comp ψ1 = E • (LinearMap.id : T1 →ₗ[S] T1) ∧
      ψ1.comp φ1 = E • (LinearMap.id : Q1 →ₗ[S] Q1) ∧
      (∀ z, g (ψ0 z) = ψ1 (gσ z)) ∧
      ∃ C : N ≃ₗ[S] ringHomTensorCarrier S S σ M,
      ∃ Φ : M →ₗ[S] ringHomTensorCarrier S S σ M,
      ∃ Ψ : ringHomTensorCarrier S S σ M →ₗ[S] M,
        (∀ z : T1, C (Submodule.Quotient.mk z) =
          ringHomTensorMap S S σ Q1 M (LinearMap.range g).mkQ z) ∧
        (∀ (a : S) (q : Q1),
          C (Submodule.Quotient.mk (ringHomTensorTmul S S σ Q1 a q)) =
            ringHomTensorTmul S S σ M a (Submodule.Quotient.mk q)) ∧
        (∀ q : Q1, Φ (Submodule.Quotient.mk q) = C (Submodule.Quotient.mk (φ1 q))) ∧
        (∀ z : T1, Ψ (C (Submodule.Quotient.mk z)) = Submodule.Quotient.mk (ψ1 z)) ∧
        Φ.comp Ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ M →ₗ[S] ringHomTensorCarrier S S σ M) ∧
        Ψ.comp Φ = E • (LinearMap.id : M →ₗ[S] M) :=
  wittFinTwoBreuilIsogeny_exists_cokernelOperators
end VasiuICM
