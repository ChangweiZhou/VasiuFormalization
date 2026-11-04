import RequestProject.Reuse.WittFinTwoBreuilCokernelResidueBasis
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
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (ht : Module.IsTorsionBy S
        (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E),
    letI := ht.module
    ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) (S ⧸ Ideal.span {E})
        (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ)) ∧
      Module.Finite (S ⧸ Ideal.span {E})
        (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) ∧
      Module.Free (S ⧸ Ideal.span {E})
        (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) :=
  wittFinTwoBreuilCokernel_exists_nativeResidueBasis
end VasiuICM
