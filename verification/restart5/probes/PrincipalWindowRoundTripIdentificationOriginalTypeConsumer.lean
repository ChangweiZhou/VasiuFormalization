import RequestProject.Reuse.PrincipalWindowRoundTripIdentification
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) (L : Type*) (T : Type*)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type*) (b : Module.Basis ι A (L × T)) [Finite ι],
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    let Ulin := principalNormalRepresentationLinearEquiv A L T E σ hE O b
    let j := principalNormalMap A L T E
    let c : (L × T) →ₗ[A] (L × T) :=
      LinearMap.prodMap (E • (LinearMap.id : L →ₗ[A] L)) (LinearMap.id : T →ₗ[A] T)
    let φ := Ulin.symm.toLinearMap.comp j
    let ψ := c.comp Ulin.toLinearMap
    ∃ h : LinearMap.range φ ≃ₗ[A] LinearMap.range j,
    ∃ Drev : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ (L × T),
    ∃ Frev : ringHomTensorCarrier A A σ (L × T) →ₛₗ[σ] ringHomTensorCarrier A A σ (L × T),
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
        ringHomTensorCarrier A A σ (L × T)) ∧
      (∀ q, (h q : L × T) = Ulin (q : ringHomTensorCarrier A A σ (L × T))) ∧
      (∀ v, Drev (φ.rangeRestrict v) = ringHomTensorTmul A A σ (L × T) 1 v) ∧
      (∀ z, Frev z = ringHomTensorTmul A A σ (L × T) 1 (ψ z)) ∧
      (∀ q, Ulin (Drev q) = O.divided (h q)) ∧
      (∀ z, Ulin (Frev z) = O.frobenius (Ulin z)) ∧
      (∀ (ψ' : ringHomTensorCarrier A A σ (L × T) →ₗ[A] (L × T))
        (D' : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ (L × T))
        (F' : ringHomTensorCarrier A A σ (L × T) →ₛₗ[σ] ringHomTensorCarrier A A σ (L × T)),
        φ.comp ψ' = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
          ringHomTensorCarrier A A σ (L × T)) →
        (∀ v, D' (φ.rangeRestrict v) = ringHomTensorTmul A A σ (L × T) 1 v) →
        (∀ z, F' z = ringHomTensorTmul A A σ (L × T) 1 (ψ' z)) →
        ψ' = ψ ∧ D' = Drev ∧ F' = Frev ∧
        (∀ q, Ulin (D' q) = O.divided (h q)) ∧
        (∀ z, Ulin (F' z) = O.frobenius (Ulin z))) :=
  principalWindow_exists_rangeRoundTripIdentification
end VasiuICM
