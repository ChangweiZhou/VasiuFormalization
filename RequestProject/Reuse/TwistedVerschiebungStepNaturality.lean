import RequestProject.Reuse.TwistedVerschiebungStep
import RequestProject.Reuse.RingHomTensorSemilinearTargetExt
noncomputable section
namespace VasiuICM
universe uW uP uP2
variable (W : Type uW) [CommRing W] (σ τ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (P2 : Type uP2) [AddCommGroup P2] [Module W P2]
  (a : P →ₗ[W] P2)
theorem ringHomTensorFlatten_map_natural :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P2
    letI := ringHomTensorTargetModule W W σ P2
    letI := ringHomTensorAddCommGroup W W τ P
    letI := ringHomTensorTargetModule W W τ P
    letI := ringHomTensorAddCommGroup W W τ P2
    letI := ringHomTensorTargetModule W W τ P2
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
    letI := ringHomTensorTargetModule W W (τ.comp σ) P
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P2
    letI := ringHomTensorTargetModule W W (τ.comp σ) P2
    (ringHomTensorMap W W (τ.comp σ) P P2 a).comp (ringHomTensorFlatten W W W σ τ P).toLinearMap =
      (ringHomTensorFlatten W W W σ τ P2).toLinearMap.comp (ringHomTensorMap W W τ (ringHomTensorCarrier W W σ P) (ringHomTensorCarrier W W σ P2) (ringHomTensorMap W W σ P P2 a)) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W σ P2
  letI := ringHomTensorTargetModule W W σ P2
  letI := ringHomTensorAddCommGroup W W τ P
  letI := ringHomTensorTargetModule W W τ P
  letI := ringHomTensorAddCommGroup W W τ P2
  letI := ringHomTensorTargetModule W W τ P2
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P2)
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P2)
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
  letI := ringHomTensorTargetModule W W (τ.comp σ) P
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P2
  letI := ringHomTensorTargetModule W W (τ.comp σ) P2
  apply ringHomTensorSemilinearTarget_ext_tmul_one W W τ (ringHomTensorCarrier W W σ P) W (ringHomTensorCarrier W W (τ.comp σ) P2) (RingHom.id W)
  intro z
  letI := σ.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [ringHomTensorTmul, TensorProduct.tmul_zero, map_zero]
  | tmul w x =>
    change (ringHomTensorMap W W (τ.comp σ) P P2 a) ((ringHomTensorFlatten W W W σ τ P)
      (ringHomTensorTmul W W τ (ringHomTensorCarrier W W σ P) 1 (ringHomTensorTmul W W σ P w x))) =
      (ringHomTensorFlatten W W W σ τ P2)
        (ringHomTensorTmul W W τ (ringHomTensorCarrier W W σ P2) 1 ((ringHomTensorMap W W σ P P2 a) (ringHomTensorTmul W W σ P w x)))
    simp only [ringHomTensorMap_tmul, ringHomTensorFlatten_tmul]
  | add z z' hz hz' =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ringHomTensorTmul, TensorProduct.tmul_add, map_add] at *
    rw [hz, hz']

theorem twistedVerschiebungStep_natural :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P2
    letI := ringHomTensorTargetModule W W σ P2
    letI := ringHomTensorAddCommGroup W W τ P
    letI := ringHomTensorTargetModule W W τ P
    letI := ringHomTensorAddCommGroup W W τ P2
    letI := ringHomTensorTargetModule W W τ P2
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
    letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P2)
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
    letI := ringHomTensorTargetModule W W (τ.comp σ) P
    letI := ringHomTensorAddCommGroup W W (τ.comp σ) P2
    letI := ringHomTensorTargetModule W W (τ.comp σ) P2
    ∀ (V : P →ₗ[W] (ringHomTensorCarrier W W σ P)) (V2 : P2 →ₗ[W] (ringHomTensorCarrier W W σ P2)),
      (ringHomTensorMap W W σ P P2 a).comp V = V2.comp a →
      (ringHomTensorMap W W (τ.comp σ) P P2 a).comp (twistedVerschiebungStep W σ P τ V) =
        (twistedVerschiebungStep W σ P2 τ V2).comp (ringHomTensorMap W W τ P P2 a) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W σ P2
  letI := ringHomTensorTargetModule W W σ P2
  letI := ringHomTensorAddCommGroup W W τ P
  letI := ringHomTensorTargetModule W W τ P
  letI := ringHomTensorAddCommGroup W W τ P2
  letI := ringHomTensorTargetModule W W τ P2
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P2)
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P2)
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
  letI := ringHomTensorTargetModule W W (τ.comp σ) P
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P2
  letI := ringHomTensorTargetModule W W (τ.comp σ) P2
  intro V V2 hV
  apply ringHomTensorSemilinearTarget_ext_tmul_one W W τ P W (ringHomTensorCarrier W W (τ.comp σ) P2) (RingHom.id W)
  intro x
  simp only [LinearMap.comp_apply, twistedVerschiebungStep_tmul, ringHomTensorMap_tmul]
  have hf := congrArg (fun f => f (ringHomTensorTmul W W τ (ringHomTensorCarrier W W σ P) 1 (V x)))
    (ringHomTensorFlatten_map_natural W σ τ P P2 a)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ringHomTensorMap_tmul] at hf
  rw [hf]
  have hx := congrArg (fun f => f x) hV
  simp only [LinearMap.comp_apply] at hx
  rw [hx]

end VasiuICM
