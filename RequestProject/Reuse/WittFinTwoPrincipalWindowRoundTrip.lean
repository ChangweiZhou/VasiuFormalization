import RequestProject.Reuse.PrincipalWindowRoundTripIdentification
import RequestProject.Reuse.WittPrincipalNormalFrobenius
import Mathlib.LinearAlgebra.Basis.Prod

/-! UNCOMPILED actual full-S principal-coordinate window-side round trip.
No finite quotient, supplied regularity, or supplied domain hypothesis. -/
noncomputable section
namespace VasiuICM
universe uK

theorem wittFinTwoPrincipalWindow_exists_rangeRoundTrip :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (r s : ℕ) (O : PrincipalNormalOperators S (Fin r → S) (Fin s → S) E σ),
    letI := ringHomTensorAddCommGroup S S σ ((Fin r → S) × (Fin s → S))
    letI := ringHomTensorTargetModule S S σ ((Fin r → S) × (Fin s → S))
    let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ (wittPrincipalNormal_regular p k (Fin s → S)) O ((Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s)))
    let j := principalNormalMap S (Fin r → S) (Fin s → S) E
    let c : ((Fin r → S) × (Fin s → S)) →ₗ[S] ((Fin r → S) × (Fin s → S)) :=
      LinearMap.prodMap (E • (LinearMap.id : (Fin r → S) →ₗ[S] (Fin r → S))) (LinearMap.id : (Fin s → S) →ₗ[S] (Fin s → S))
    let φ := Ulin.symm.toLinearMap.comp j
    let ψ := c.comp Ulin.toLinearMap
    ∃ h : LinearMap.range φ ≃ₗ[S] LinearMap.range j,
    ∃ Drev : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)),
    ∃ Frev : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)) →ₛₗ[σ] ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)),
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)) →ₗ[S]
        ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S))) ∧
      (∀ q, (h q : (Fin r → S) × (Fin s → S)) = Ulin (q : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)))) ∧
      (∀ v, Drev (φ.rangeRestrict v) = ringHomTensorTmul S S σ ((Fin r → S) × (Fin s → S)) 1 v) ∧
      (∀ z, Frev z = ringHomTensorTmul S S σ ((Fin r → S) × (Fin s → S)) 1 (ψ z)) ∧
      (∀ q, Ulin (Drev q) = O.divided (h q)) ∧
      (∀ z, Ulin (Frev z) = O.frobenius (Ulin z)) ∧
      (∀ (ψ' : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)) →ₗ[S] ((Fin r → S) × (Fin s → S)))
        (D' : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)))
        (F' : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)) →ₛₗ[σ] ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S))),
        φ.comp ψ' = E • (LinearMap.id : ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S)) →ₗ[S]
          ringHomTensorCarrier S S σ ((Fin r → S) × (Fin s → S))) →
        (∀ v, D' (φ.rangeRestrict v) = ringHomTensorTmul S S σ ((Fin r → S) × (Fin s → S)) 1 v) →
        (∀ z, F' z = ringHomTensorTmul S S σ ((Fin r → S) × (Fin s → S)) 1 (ψ' z)) →
        ψ' = ψ ∧ D' = Drev ∧ F' = Frev ∧
        (∀ q, Ulin (D' q) = O.divided (h q)) ∧
        (∀ z, Ulin (F' z) = O.frobenius (Ulin z))) := by
  intro p _ k _ _ _ S E σ r s O
  exact principalWindow_exists_rangeRoundTripIdentification S (Fin r → S) (Fin s → S) E σ
    (wittPrincipalNormal_regular p k (Fin s → S)) O (Fin r ⊕ Fin s)
    ((Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s)))

end VasiuICM
#print axioms VasiuICM.wittFinTwoPrincipalWindow_exists_rangeRoundTrip
