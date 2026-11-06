import RequestProject.Reuse.BreuilCokernelReversePair
import RequestProject.Reuse.WittFinTwoDividedFrobenius

/-! UNCOMPILED actual full power-series domain specialization. No assertion
that a finite quotient is a domain; no cokernel freeness or group association. -/
noncomputable section
namespace VasiuICM
universe uK uQ uI

theorem wittFinTwoBreuilCokernel_existsUnique_reversePair :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    ∀ φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q,
      (∀ z : ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ, E • z = 0) →
      Function.Injective φ ∧
      ∃! ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
        φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S]
          ringHomTensorCarrier S S σ Q) ∧
        ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI : IsDomain S := wittFinTwo_isDomain p k
  exact breuilCokernel_existsUnique_reversePair S Q ι b E
    (wittFinTwoRelation_ne_zero p k) σ

end VasiuICM
#print axioms VasiuICM.wittFinTwoBreuilCokernel_existsUnique_reversePair
