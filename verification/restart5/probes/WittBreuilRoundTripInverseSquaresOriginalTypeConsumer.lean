import RequestProject.Reuse.WittBreuilRoundTripInverseSquares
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
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E),
    ∃ r s : ℕ,
    ∃ e : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] ringHomTensorCarrier S S σ Q,
    ∃ U : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] ((Fin r → S) × (Fin s → S)),
    ∃ O : PrincipalNormalOperators S (Fin r → S) (Fin s → S) E σ,
    ∃ a : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] Q,
      O.frobenius = idealNormalFrobenius S σ (σ E) (Fin r) (Fin s) U ∧
      (∀ q, O.divided q = idealNormalSubmoduleDivided S (Ideal.span {E}) σ
        (wittFinTwoDividedFrobenius p k) (Fin r) (Fin s) U
        (principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E q)) ∧
      (∀ v, φ (a v) = e (principalNormalMap S (Fin r → S) (Fin s → S) E v)) ∧
      (letI := ringHomTensorAddCommGroup S S σ ((Fin r → S) × (Fin s → S));
       letI := ringHomTensorTargetModule S S σ ((Fin r → S) × (Fin s → S));
       let bV := (Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s));
       let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ
         (wittPrincipalNormal_regular p k (Fin s → S)) O bV;
       let c : ((Fin r → S) × (Fin s → S)) →ₗ[S] ((Fin r → S) × (Fin s → S)) :=
         LinearMap.prodMap (E • (LinearMap.id : (Fin r → S) →ₗ[S] (Fin r → S)))
           (LinearMap.id : (Fin s → S) →ₗ[S] (Fin s → S));
       let φforward := Ulin.symm.toLinearMap.comp (principalNormalMap S (Fin r → S) (Fin s → S) E);
       let ψforward := c.comp Ulin.toLinearMap;
       let aσ := ringHomTensorMap S S σ ((Fin r → S) × (Fin s → S)) Q a.toLinearMap;
       e.toLinearMap.comp Ulin.toLinearMap = aσ ∧
       ∃ ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
         φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S]
           ringHomTensorCarrier S S σ Q) ∧
         ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) ∧
         (∀ v, aσ (φforward v) = φ (a v)) ∧
         (∀ z, a (ψforward z) = ψ (aσ z)) ∧
         (let bσ := ringHomTensorMap S S σ Q ((Fin r → S) × (Fin s → S)) a.symm.toLinearMap;
          bσ.comp aσ = (LinearMap.id : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)) →ₗ[S]
            ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S))) ∧
          aσ.comp bσ = (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
          (∀ q, bσ (φ q) = φforward (a.symm q)) ∧
          (∀ z, a.symm (ψ z) = ψforward (bσ z)))) :=
  wittBreuil_exists_roundTripInverseSquares
end VasiuICM
