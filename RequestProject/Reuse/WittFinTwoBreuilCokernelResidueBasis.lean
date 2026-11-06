import RequestProject.Reuse.LocalBreuilCokernelResidueBasis
import RequestProject.Reuse.WittFinTwoRelationNotSquare

/-! UNCOMPILED actual full-S Breuil-map cokernel specialization. The supplied
finite basis is on Q, never on the cokernel. Native tensor and ht.module retained. -/
noncomputable section
namespace VasiuICM
universe uK uQ uI

theorem wittFinTwoBreuilCokernel_exists_nativeResidueBasis :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι],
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
        (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI : IsDomain S := wittFinTwo_isDomain p k
  exact localBreuilCokernel_exists_nativeResidueBasis S Q ι b E
    (wittFinTwoRelation_not_mem_maximalIdeal_sq p k) σ

end VasiuICM
#print axioms VasiuICM.wittFinTwoBreuilCokernel_exists_nativeResidueBasis
