import RequestProject.Reuse.WittFinTwoBreuilReversePair
noncomputable section
namespace VasiuICM
example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type*) [AddCommGroup Q] [Module S Q]
      (ι : Type*) (b : Module.Basis ι S Q) [Finite ι],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    ∀ φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q,
      (∀ z : ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ, E • z = 0) →
      Function.Injective φ ∧
      ∃! ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
        φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S]
          ringHomTensorCarrier S S σ Q) ∧
        ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) :=
  wittFinTwoBreuilCokernel_existsUnique_reversePair
end VasiuICM
