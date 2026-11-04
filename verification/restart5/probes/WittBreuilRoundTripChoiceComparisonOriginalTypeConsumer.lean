import RequestProject.Reuse.WittBreuilRoundTripChoiceComparison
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
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E)
      (r1 s1 r2 s2 : ℕ),
    let V := (Fin r1 → S) × (Fin s1 → S)
    let W := (Fin r2 → S) × (Fin s2 → S)
    ∀ (O1 : PrincipalNormalOperators S (Fin r1 → S) (Fin s1 → S) E σ)
      (O2 : PrincipalNormalOperators S (Fin r2 → S) (Fin s2 → S) E σ)
      (a1 : V ≃ₗ[S] Q) (a2 : W ≃ₗ[S] Q),
    letI := ringHomTensorAddCommGroup S S σ V
    letI := ringHomTensorTargetModule S S σ V
    letI := ringHomTensorAddCommGroup S S σ W
    letI := ringHomTensorTargetModule S S σ W
    let U1 := principalNormalRepresentationLinearEquiv S (Fin r1 → S) (Fin s1 → S) E σ
      (wittPrincipalNormal_regular p k (Fin s1 → S)) O1
      ((Pi.basisFun S (Fin r1)).prod (Pi.basisFun S (Fin s1)))
    let U2 := principalNormalRepresentationLinearEquiv S (Fin r2 → S) (Fin s2 → S) E σ
      (wittPrincipalNormal_regular p k (Fin s2 → S)) O2
      ((Pi.basisFun S (Fin r2)).prod (Pi.basisFun S (Fin s2)))
    let c1 : V →ₗ[S] V := LinearMap.prodMap
      (E • (LinearMap.id : (Fin r1 → S) →ₗ[S] (Fin r1 → S)))
      (LinearMap.id : (Fin s1 → S) →ₗ[S] (Fin s1 → S))
    let c2 : W →ₗ[S] W := LinearMap.prodMap
      (E • (LinearMap.id : (Fin r2 → S) →ₗ[S] (Fin r2 → S)))
      (LinearMap.id : (Fin s2 → S) →ₗ[S] (Fin s2 → S))
    let φ1 := U1.symm.toLinearMap.comp (principalNormalMap S (Fin r1 → S) (Fin s1 → S) E)
    let φ2 := U2.symm.toLinearMap.comp (principalNormalMap S (Fin r2 → S) (Fin s2 → S) E)
    let ψ1 := c1.comp U1.toLinearMap
    let ψ2 := c2.comp U2.toLinearMap
    let a1σ := ringHomTensorMap S S σ V Q a1.toLinearMap
    let a2σ := ringHomTensorMap S S σ W Q a2.toLinearMap
    ∀ (ψQ1 ψQ2 : ringHomTensorCarrier S S σ Q →ₗ[S] Q),
    (φ.comp ψQ1 = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
      ψQ1.comp φ = E • (LinearMap.id : Q →ₗ[S] Q)) →
    (φ.comp ψQ2 = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
      ψQ2.comp φ = E • (LinearMap.id : Q →ₗ[S] Q)) →
    (∀ v, a1σ (φ1 v) = φ (a1 v)) →
    (∀ z, a1 (ψ1 z) = ψQ1 (a1σ z)) →
    (∀ w, a2σ (φ2 w) = φ (a2 w)) →
    (∀ z, a2 (ψ2 z) = ψQ2 (a2σ z)) →
    let c := a1.trans a2.symm
    let cσ := ringHomTensorMap S S σ V W c.toLinearMap;
      ψQ1 = ψQ2 ∧
      (∀ v, a2 (c v) = a1 v) ∧
      cσ = (ringHomTensorMap S S σ Q W a2.symm.toLinearMap).comp a1σ ∧
      (∀ v, cσ (φ1 v) = φ2 (c v)) ∧
      (∀ z, c (ψ1 z) = ψ2 (cσ z)) ∧
      (∀ d : V →ₗ[S] W, (∀ v, a2 (d v) = a1 v) → d = c.toLinearMap) ∧
      (a1.trans a1.symm = LinearEquiv.refl S V) ∧
      c.symm = a2.trans a1.symm ∧
      (∀ (r3 s3 : ℕ) (a3 : ((Fin r3 → S) × (Fin s3 → S)) ≃ₗ[S] Q),
        let X := (Fin r3 → S) × (Fin s3 → S)
        letI := ringHomTensorAddCommGroup S S σ X
        letI := ringHomTensorTargetModule S S σ X
        c.trans (a2.trans a3.symm) = a1.trans a3.symm ∧
        ringHomTensorMap S S σ V X (a1.trans a3.symm).toLinearMap =
          (ringHomTensorMap S S σ W X (a2.trans a3.symm).toLinearMap).comp cσ) :=
  wittBreuil_roundTrip_choiceComparison
end VasiuICM
