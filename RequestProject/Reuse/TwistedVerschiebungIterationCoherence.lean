import RequestProject.Reuse.TwistedVerschiebungIteration
import RequestProject.Reuse.RingHomTensorSemilinearTargetExt
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]

theorem ringHomTensorFlatten_identity_outer :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorTargetModule W W (RingHom.id W) (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorAddCommGroup W W ((RingHom.id W).comp σ) P
    letI := ringHomTensorTargetModule W W ((RingHom.id W).comp σ) P
    ∀ z : ringHomTensorCarrier W W σ P,
      ringHomTensorFlatten W W W σ (RingHom.id W) P
        (ringHomTensorIdentityUnit W (ringHomTensorCarrier W W σ P) z) = z := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W (RingHom.id W) (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W (RingHom.id W) (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W ((RingHom.id W).comp σ) P
  letI := ringHomTensorTargetModule W W ((RingHom.id W).comp σ) P
  have h : (ringHomTensorFlatten W W W σ (RingHom.id W) P).toLinearMap.comp
      (ringHomTensorIdentityUnit W (ringHomTensorCarrier W W σ P)) =
      (LinearMap.id : ringHomTensorCarrier W W σ P →ₗ[W] ringHomTensorCarrier W W σ P) := by
    apply ringHomTensorSemilinearTarget_ext_tmul_one W W σ P W
      (ringHomTensorCarrier W W σ P) (RingHom.id W)
    intro x
    change ringHomTensorFlatten W W W σ (RingHom.id W) P
      (ringHomTensorIdentityUnit W (ringHomTensorCarrier W W σ P)
        (ringHomTensorTmul W W σ P 1 x)) = ringHomTensorTmul W W σ P 1 x
    rw [ringHomTensorIdentityUnit_apply, ringHomTensorFlatten_tmul]
    simp only [map_one, mul_one]
    rfl
  intro z
  exact congrArg (fun f => f z) h

theorem twistedVerschiebungIterate_one :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ V : P →ₗ[W] ringHomTensorCarrier W W σ P,
      twistedVerschiebungIterate W σ P V 1 = V := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ 1) P
  letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ 1) P
  intro V
  apply LinearMap.ext
  intro x
  rw [twistedVerschiebungIterate_succ, twistedVerschiebungIterate_zero]
  change twistedVerschiebungStep W σ P (RingHom.id W) V
    (ringHomTensorTmul W W (RingHom.id W) P 1 x) = V x
  rw [twistedVerschiebungStep_tmul]
  exact ringHomTensorFlatten_identity_outer W σ P (V x)

theorem twistedVerschiebungIterate_two :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W (σ.comp σ) P
    letI := ringHomTensorTargetModule W W (σ.comp σ) P
    ∀ V : P →ₗ[W] ringHomTensorCarrier W W σ P,
      twistedVerschiebungIterate W σ P V 2 = twistedVerschiebungSecond W σ P V := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P
  letI := ringHomTensorTargetModule W W (σ.comp σ) P
  letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ 2) P
  letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ 2) P
  intro V
  apply LinearMap.ext
  intro x
  rw [twistedVerschiebungIterate_succ, twistedVerschiebungIterate_one]
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorFlatten_identity_outer
#print axioms VasiuICM.ringHomTensorFlatten_identity_outer
#check @VasiuICM.twistedVerschiebungIterate_one
#print axioms VasiuICM.twistedVerschiebungIterate_one
#check @VasiuICM.twistedVerschiebungIterate_two
#print axioms VasiuICM.twistedVerschiebungIterate_two
