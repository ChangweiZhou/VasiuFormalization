import RequestProject.Reuse.WittBreuilRoundTripPairSquares
import RequestProject.Reuse.BreuilPairInverseComparison

/-! UNCOMPILED actual same-tuple two-way Breuil comparison. No category equivalence. -/
noncomputable section
namespace VasiuICM
universe uK uQ uI

theorem wittBreuil_exists_roundTripInverseSquares :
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
          (∀ z, a.symm (ψ z) = ψforward (bσ z)))) := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI := ringHomTensorAddCommGroup S S σ Q
  letI := ringHomTensorTargetModule S S σ Q
  intro φ ht
  obtain ⟨r, s, e, U, O, a, hOF, hOD, hread, hb⟩ :=
    wittBreuil_exists_roundTripPairSquares p k Q ι b φ ht
  refine ⟨r, s, e, U, O, a, hOF, hOD, hread, ?_⟩
  let V := (Fin r → S) × (Fin s → S)
  letI := ringHomTensorAddCommGroup S S σ V
  letI := ringHomTensorTargetModule S S σ V
  let bV := (Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s))
  let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ
    (wittPrincipalNormal_regular p k (Fin s → S)) O bV
  let c : V →ₗ[S] V := LinearMap.prodMap
    (E • (LinearMap.id : (Fin r → S) →ₗ[S] (Fin r → S)))
    (LinearMap.id : (Fin s → S) →ₗ[S] (Fin s → S))
  let aσ := ringHomTensorMap S S σ V Q a.toLinearMap
  obtain ⟨hlin, ψ, hp, hp', hφ, hψ⟩ := hb
  refine ⟨hlin, ψ, hp, hp', hφ, hψ, ?_⟩
  exact breuilPair_inverseComparison S σ V Q a
    (Ulin.symm.toLinearMap.comp (principalNormalMap S (Fin r → S) (Fin s → S) E))
    (c.comp Ulin.toLinearMap) φ ψ hφ hψ

end VasiuICM
#print axioms VasiuICM.wittBreuil_exists_roundTripInverseSquares
