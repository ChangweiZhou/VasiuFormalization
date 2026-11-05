import RequestProject.Reuse.RingHomTensorFlatten
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
def twistedVerschiebungStep (τ : W →+* W) :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  (P →ₗ[W] (ringHomTensorCarrier W W σ P)) →
  letI := ringHomTensorAddCommGroup W W τ P;
  letI := ringHomTensorTargetModule W W τ P;
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P;
  letI := ringHomTensorTargetModule W W (τ.comp σ) P;
  (ringHomTensorCarrier W W τ P) →ₗ[W] (ringHomTensorCarrier W W (τ.comp σ) P) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W τ P
  letI := ringHomTensorTargetModule W W τ P
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
  letI := ringHomTensorTargetModule W W (τ.comp σ) P
  exact (ringHomTensorFlatten W W W σ τ P).toLinearMap.comp
    (ringHomTensorMap W W τ P (ringHomTensorCarrier W W σ P) V)

theorem twistedVerschiebungStep_tmul (τ : W →+* W) :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  ∀ (V : P →ₗ[W] (ringHomTensorCarrier W W σ P)),
  letI := ringHomTensorAddCommGroup W W τ P;
  letI := ringHomTensorTargetModule W W τ P;
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P;
  letI := ringHomTensorTargetModule W W (τ.comp σ) P;
  ∀ (w : W) (x : P),
    twistedVerschiebungStep W σ P τ V (ringHomTensorTmul W W τ P w x) =
      ringHomTensorFlatten W W W σ τ P (ringHomTensorTmul W W τ (ringHomTensorCarrier W W σ P) w (V x)) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W τ P
  letI := ringHomTensorTargetModule W W τ P
  letI := ringHomTensorAddCommGroup W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W τ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W (τ.comp σ) P
  letI := ringHomTensorTargetModule W W (τ.comp σ) P
  intro w x
  rfl

def twistedVerschiebungSecond :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  (P →ₗ[W] (ringHomTensorCarrier W W σ P)) →
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  letI := ringHomTensorAddCommGroup W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P;
  letI := ringHomTensorTargetModule W W (σ.comp σ) P;
  P →ₗ[W] (ringHomTensorCarrier W W (σ.comp σ) P) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W σ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W σ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P
  letI := ringHomTensorTargetModule W W (σ.comp σ) P
  exact (twistedVerschiebungStep W σ P σ V).comp V

theorem twistedVerschiebungSecond_apply :
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  ∀ (V : P →ₗ[W] (ringHomTensorCarrier W W σ P)),
  letI := ringHomTensorAddCommGroup W W σ P;
  letI := ringHomTensorTargetModule W W σ P;
  letI := ringHomTensorAddCommGroup W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorTargetModule W W σ (ringHomTensorCarrier W W σ P);
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P;
  letI := ringHomTensorTargetModule W W (σ.comp σ) P;
  ∀ x : P,
    twistedVerschiebungSecond W σ P V x = twistedVerschiebungStep W σ P σ V (V x) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W σ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorTargetModule W W σ (ringHomTensorCarrier W W σ P)
  letI := ringHomTensorAddCommGroup W W (σ.comp σ) P
  letI := ringHomTensorTargetModule W W (σ.comp σ) P
  intro x
  rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedVerschiebungStep
#print axioms VasiuICM.twistedVerschiebungStep
#check @VasiuICM.twistedVerschiebungStep_tmul
#print axioms VasiuICM.twistedVerschiebungStep_tmul
#check @VasiuICM.twistedVerschiebungSecond
#print axioms VasiuICM.twistedVerschiebungSecond
#check @VasiuICM.twistedVerschiebungSecond_apply
#print axioms VasiuICM.twistedVerschiebungSecond_apply
