import RequestProject.Reuse.WittBreuilRangeWindowMorphism
noncomputable section
namespace VasiuICM
example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type*) [AddCommGroup Q] [Module S Q]
      (R : Type*) [AddCommGroup R] [Module S R]
      (ι : Type*) (b : Module.Basis ι S Q) [Finite ι]
      (κ : Type*) (b' : Module.Basis κ S R) [Finite κ],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    letI := ringHomTensorAddCommGroup S S σ R
    letI := ringHomTensorTargetModule S S σ R
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (φ' : R →ₗ[S] ringHomTensorCarrier S S σ R)
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E)
      (ht' : Module.IsTorsionBy S (ringHomTensorCarrier S S σ R ⧸ LinearMap.range φ') E),
    ∃ ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
    ∃ ψ' : ringHomTensorCarrier S S σ R →ₗ[S] R,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ F : ringHomTensorCarrier S S σ Q →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ D' : LinearMap.range φ' →ₛₗ[σ] ringHomTensorCarrier S S σ R,
    ∃ F' : ringHomTensorCarrier S S σ R →ₛₗ[σ] ringHomTensorCarrier S S σ R,
      (φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
       ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) ∧
       (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul S S σ Q 1 q) ∧
       (∀ z, F z = ringHomTensorTmul S S σ Q 1 (ψ z)) ∧
       (∀ z : ringHomTensorCarrier S S σ Q, E • z ∈ LinearMap.range φ) ∧
       (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ Q)
         (q : LinearMap.range φ), (q : ringHomTensorCarrier S S σ Q) = (a : S) • v →
         D q = wittFinTwoDividedFrobenius p k a • F v) ∧
       Submodule.span S (Set.range D) = ⊤) ∧
      (φ'.comp ψ' = E • (LinearMap.id : ringHomTensorCarrier S S σ R →ₗ[S] ringHomTensorCarrier S S σ R) ∧
       ψ'.comp φ' = E • (LinearMap.id : R →ₗ[S] R) ∧
       (∀ q : R, D' (φ'.rangeRestrict q) = ringHomTensorTmul S S σ R 1 q) ∧
       (∀ z, F' z = ringHomTensorTmul S S σ R 1 (ψ' z)) ∧
       (∀ z : ringHomTensorCarrier S S σ R, E • z ∈ LinearMap.range φ') ∧
       (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ R)
         (q : LinearMap.range φ'), (q : ringHomTensorCarrier S S σ R) = (a : S) • v →
         D' q = wittFinTwoDividedFrobenius p k a • F' v) ∧
       Submodule.span S (Set.range D') = ⊤) ∧
      (∀ f : Q →ₗ[S] R,
        let fσ := ringHomTensorMap S S σ Q R f;
        (∀ q, fσ (φ q) = φ' (f q)) →
          (∀ z, f (ψ z) = ψ' (fσ z)) ∧
          ∃ h : LinearMap.range φ →ₗ[S] LinearMap.range φ',
            (∀ q, (h q : ringHomTensorCarrier S S σ R) = fσ (q : ringHomTensorCarrier S S σ Q)) ∧
            (∀ q, h (φ.rangeRestrict q) = φ'.rangeRestrict (f q)) ∧
            (∀ q, fσ (D q) = D' (h q)) ∧
            (∀ z, fσ (F z) = F' (fσ z))) :=
  wittBreuil_exists_rangeWindowMorphism
end VasiuICM
