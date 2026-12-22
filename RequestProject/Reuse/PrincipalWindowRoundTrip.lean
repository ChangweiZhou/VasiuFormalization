import RequestProject.Reuse.PrincipalNormalRepresentationInverse
import RequestProject.Reuse.ScalarExtensionSemilinear

/-! UNCOMPILED window-side round trip on a fixed actual principal decomposition.
Generic algebraic carrier/operator comparison, not a full-S or categorical assertion. -/
noncomputable section
namespace VasiuICM
universe uA uL uT uI

theorem principalWindow_exists_rangeRoundTrip :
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
      (∀ q, (h q : L × T) = Ulin (q : ringHomTensorCarrier A A σ (L × T))) ∧
      (∀ v, Drev (φ.rangeRestrict v) = ringHomTensorTmul A A σ (L × T) 1 v) ∧
      (∀ z, Frev z = ringHomTensorTmul A A σ (L × T) 1 (ψ z)) ∧
      (∀ q, Ulin (Drev q) = O.divided (h q)) ∧
      (∀ z, Ulin (Frev z) = O.frobenius (Ulin z)) := by
  intro A L T _ _ _ _ _ E σ hE O ι b _
  letI := ringHomTensorAddCommGroup A A σ (L × T)
  letI := ringHomTensorTargetModule A A σ (L × T)
  intro Ulin j c φ ψ
  have hinj : Function.Injective φ :=
    Ulin.symm.injective.comp (principalNormalMap_injective A L T E hE)
  let er : (L × T) ≃ₗ[A] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  let coord := principalNormalCoordinateEquiv A L T E hE
  let h : LinearMap.range φ ≃ₗ[A] LinearMap.range j := er.symm.trans coord
  let oneTensor : (L × T) →ₛₗ[σ] ringHomTensorCarrier A A σ (L × T) :=
    ringHomTensorSemilinear A A σ (L × T) (ringHomTensorCarrier A A σ (L × T)) LinearMap.id
  let Drev := oneTensor.comp er.symm.toLinearMap
  let Frev := oneTensor.comp ψ
  have hcoe (q : LinearMap.range φ) : (h q : L × T) = Ulin (q : ringHomTensorCarrier A A σ (L × T)) := by
    obtain ⟨v,rfl⟩ := er.surjective q
    change j (er.symm (er v)) = Ulin (Ulin.symm (j v))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have hDread (v : L × T) : Drev (φ.rangeRestrict v) = ringHomTensorTmul A A σ (L × T) 1 v := by
    change oneTensor (er.symm (er v)) = ringHomTensorTmul A A σ (L × T) 1 v
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hcoordc (v : L × T) : coord (c v) = principalNormalIdealSMul A L T E 1 v := by
    apply Subtype.ext
    change (E • v.1, E • v.2) = (E * 1) • v
    rw [mul_one]
    rfl
  refine ⟨h,Drev,Frev,hcoe,hDread,fun _ => rfl,?_,?_⟩
  · intro q
    change Ulin (ringHomTensorTmul A A σ (L × T) 1 (er.symm q)) = O.divided (coord (er.symm q))
    rw [principalNormalRepresentationLinearEquiv_tmul, one_smul]
  · intro z
    change Ulin (ringHomTensorTmul A A σ (L × T) 1 (c (Ulin z))) = O.frobenius (Ulin z)
    rw [principalNormalRepresentationLinearEquiv_tmul, one_smul]
    change O.divided (coord (c (Ulin z))) = O.frobenius (Ulin z)
    rw [hcoordc]
    simpa only [map_one, one_smul] using! O.ideal_action 1 (Ulin z)

end VasiuICM
#print axioms VasiuICM.principalWindow_exists_rangeRoundTrip
