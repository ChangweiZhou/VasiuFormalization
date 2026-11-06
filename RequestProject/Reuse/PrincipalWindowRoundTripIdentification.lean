import RequestProject.Reuse.PrincipalWindowRoundTrip

/-! UNCOMPILED identification of any valid reverse tuple with the explicit principal round trip. -/
noncomputable section
namespace VasiuICM
universe uA uL uT uI

theorem principalWindow_exists_rangeRoundTripIdentification :
    ∀ (A : Type uA) (L : Type uL) (T : Type uT)
      [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
      (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)
      (O : PrincipalNormalOperators A L T E σ)
      (ι : Type uI) (b : Module.Basis ι A (L × T)) [Finite ι],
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
        (∀ z, Ulin (F' z) = O.frobenius (Ulin z))) := by
  intro A L T _ _ _ _ _ E σ hE O ι b _
  letI := ringHomTensorAddCommGroup A A σ (L × T)
  letI := ringHomTensorTargetModule A A σ (L × T)
  intro Ulin j c φ ψ
  obtain ⟨h, Drev, Frev, hcoe, hDread, hFread, hDsq, hFsq⟩ :=
    principalWindow_exists_rangeRoundTrip A L T E σ hE O ι b
  have hinj : Function.Injective φ :=
    Ulin.symm.injective.comp (principalNormalMap_injective A L T E hE)
  have hjc (v : L × T) : j (c v) = E • v := by
    rfl
  have hprod : φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ (L × T) →ₗ[A]
      ringHomTensorCarrier A A σ (L × T)) := by
    apply LinearMap.ext
    intro z
    change Ulin.symm (j (c (Ulin z))) = E • z
    rw [hjc, map_smul, LinearEquiv.symm_apply_apply]
  refine ⟨h, Drev, Frev, hprod, hcoe, hDread, hFread, hDsq, hFsq, ?_⟩
  intro ψ' D' F' hp' hD' hF'
  have hψeq : ψ' = ψ := by
    apply LinearMap.ext
    intro z
    apply hinj
    exact (LinearMap.congr_fun hp' z).trans (LinearMap.congr_fun hprod z).symm
  have hDeq : D' = Drev := by
    apply LinearMap.ext
    intro q
    obtain ⟨v, hv⟩ := q.property
    have hq : φ.rangeRestrict v = q := Subtype.ext hv
    rw [← hq, hD', hDread]
  have hFeq : F' = Frev := by
    apply LinearMap.ext
    intro z
    rw [hF', hFread, hψeq]
  refine ⟨hψeq, hDeq, hFeq, ?_, ?_⟩
  · intro q
    rw [hDeq]
    exact hDsq q
  · intro z
    rw [hFeq]
    exact hFsq z

end VasiuICM
#print axioms VasiuICM.principalWindow_exists_rangeRoundTripIdentification
