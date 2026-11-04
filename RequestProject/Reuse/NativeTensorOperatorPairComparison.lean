import RequestProject.Reuse.NormalOriginalSourceTensorHodgeSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uX uY
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (X : Type uX) (Y : Type uY) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module B Y]
  (QX : Submodule A X) (QY : Submodule B Y)
  (σ : A →+* A) (τ : B →+* B)
  (FX : X →ₛₗ[σ] X) (DX : QX →ₛₗ[σ] X)
  (FY : Y →ₛₗ[τ] Y) (DY : QY →ₛₗ[τ] Y)
  (R : X →ₛₗ[f] Y) (RQ : QX →ₛₗ[f] QY)
  (hRF : ∀ x : X, R (FX x) = FY (R x))
  (hRD : ∀ q : QX, R (DX q) = DY (RQ q))

include hRF hRD

theorem nativeTensorOperatorPair_comparison_of_readbacks :
    letI := ringHomTensorAddCommGroup A B f QX
    letI := ringHomTensorAddCommGroup A B f X
    letI := ringHomTensorTargetModule A B f QX
    letI := ringHomTensorTargetModule A B f X
    ∀ (E : ringHomTensorCarrier A B f X ≃ₗ[B] Y) (EQ : (LinearMap.range (ringHomTensorMap A B f QX X QX.subtype)) ≃ₗ[B] QY),
    (∀ x : X, E (ringHomTensorTmul A B f X 1 x) = R x) →
    (∀ q : QX, EQ (normalOriginalSourceTensorHodgeGenerator A B f X QX q) = RQ q) →
    ∀ ops : (ringHomTensorCarrier A B f X →ₛₗ[τ] ringHomTensorCarrier A B f X) × ((LinearMap.range (ringHomTensorMap A B f QX X QX.subtype)) →ₛₗ[τ] ringHomTensorCarrier A B f X),
    ((∀ x : X, ops.1 (ringHomTensorTmul A B f X 1 x) = ringHomTensorTmul A B f X 1 (FX x)) ∧
      (∀ q : QX, ops.2 (normalOriginalSourceTensorHodgeGenerator A B f X QX q) = ringHomTensorTmul A B f X 1 (DX q))) →
    E.toLinearMap.comp ops.1 = FY.comp E.toLinearMap ∧
    E.toLinearMap.comp ops.2 = DY.comp EQ.toLinearMap
 := by
  letI := ringHomTensorAddCommGroup A B f QX
  letI := ringHomTensorAddCommGroup A B f X
  letI := ringHomTensorTargetModule A B f QX
  letI := ringHomTensorTargetModule A B f X
  intro E EQ hE hEQ ops hpure
  constructor
  · apply ringHomTensorSemilinear_ext_tmul_one A B f X Y τ
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hpure.1, hE, hE, hRF]
  · apply normalOriginalSourceTensorHodgeSemilinear_ext_generator A B f X Y τ QX
    intro q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hpure.2, hE, hEQ, hRD]

end VasiuICM
