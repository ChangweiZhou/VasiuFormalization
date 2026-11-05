import RequestProject.Reuse.TwistedVerschiebungIteration
import RequestProject.Reuse.TwistedVerschiebungStepNaturality
noncomputable section
namespace VasiuICM
universe uW uP uP2
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (P2 : Type uP2) [AddCommGroup P2] [Module W P2]
  (a : P →ₗ[W] P2)
theorem twistedVerschiebungIterate_natural :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P2
    letI := ringHomTensorTargetModule W W σ P2
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P)
      (V2 : P2 →ₗ[W] ringHomTensorCarrier W W σ P2),
      (ringHomTensorMap W W σ P P2 a).comp V = V2.comp a →
      ∀ n : ℕ,
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P2
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P2
    (ringHomTensorMap W W (twistedCoefficientPower W σ n) P P2 a).comp
        (twistedVerschiebungIterate W σ P V n) =
      (twistedVerschiebungIterate W σ P2 V2 n).comp a := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W σ P2
  letI := ringHomTensorTargetModule W W σ P2
  intro V V2 hV n
  induction n with
  | zero =>
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ 0) P
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ 0) P
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ 0) P2
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ 0) P2
      apply LinearMap.ext
      intro x
      exact ringHomTensorMap_tmul W W (RingHom.id W) P P2 a 1 x
  | succ n ih =>
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ (n+1)) P
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ (n+1)) P
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ (n+1)) P2
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ (n+1)) P2
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P2
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P2
      letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P
      letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P
      letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P2
      letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P2
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, twistedVerschiebungIterate_succ]
      have hs := congrArg (fun f => f (twistedVerschiebungIterate W σ P V n x))
        (twistedVerschiebungStep_natural W σ (twistedCoefficientPower W σ n) P P2 a V V2 hV)
      simp only [LinearMap.comp_apply] at hs
      have hx := congrArg (fun f => f x) ih
      simp only [LinearMap.comp_apply] at hx
      exact hs.trans (congrArg (twistedVerschiebungStep W σ P2 (twistedCoefficientPower W σ n) V2) hx)
end VasiuICM
