import RequestProject.Reuse.WittBreuilRoundTripLinearization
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
       e.toLinearMap.comp Ulin.toLinearMap =
         ringHomTensorMap S S σ ((Fin r → S) × (Fin s → S)) Q a.toLinearMap) :=
  wittBreuil_exists_roundTripLinearization
end VasiuICM
