import RequestProject.Reuse.WittBreuilAdditiveRangePresentation
noncomputable section
namespace WittBreuilAdditiveOriginalConsumer
open VasiuICM
universe uA uQ uK uI
def consume_breuilAdditiveRelation
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (Q : Type uQ) [AddCommGroup Q] [Module A Q] :
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    (Q →ₗ[A] ringHomTensorCarrier A A σ Q) → (Q →+ ringHomTensorCarrier A A σ Q) := by
  exact VasiuICM.breuilAdditiveRelation A σ Q

theorem consume_breuilAdditiveRelation_apply
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (Q : Type uQ) [AddCommGroup Q] [Module A Q] :
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q) (q : Q),
      breuilAdditiveRelation A σ Q φ q = ringHomTensorTmul A A σ Q 1 q - φ q := by
  exact VasiuICM.breuilAdditiveRelation_apply A σ Q

theorem consume_breuilRangeWindow_additiveRelation_range
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (Q : Type uQ) [AddCommGroup Q] [Module A Q] :
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q),
      (∀ q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) →
      (windowAdditiveDifferential (LinearMap.range φ) D).range =
        (breuilAdditiveRelation A σ Q φ).range := by
  exact VasiuICM.breuilRangeWindow_additiveRelation_range A σ Q

theorem consume_wittBreuil_exists_additiveRangePresentation :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E),
    ∃ ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ F : ringHomTensorCarrier S S σ Q →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
      ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) ∧
      (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul S S σ Q 1 q) ∧
      (∀ z, F z = ringHomTensorTmul S S σ Q 1 (ψ z)) ∧
      (∀ z : ringHomTensorCarrier S S σ Q, E • z ∈ LinearMap.range φ) ∧
      (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ Q)
        (q : LinearMap.range φ), (q : ringHomTensorCarrier S S σ Q) = (a : S) • v →
        D q = wittFinTwoDividedFrobenius p k a • F v) ∧
      Submodule.span S (Set.range D) = ⊤ ∧
      (∀ q : Q, windowAdditiveDifferential (LinearMap.range φ) D (φ.rangeRestrict q) =
        ringHomTensorTmul S S σ Q 1 q - φ q) ∧
      (windowAdditiveDifferential (LinearMap.range φ) D).range =
        (breuilAdditiveRelation S σ Q φ).range := by
  exact VasiuICM.wittBreuil_exists_additiveRangePresentation

end WittBreuilAdditiveOriginalConsumer
