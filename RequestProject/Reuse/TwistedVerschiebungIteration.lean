import RequestProject.Reuse.TwistedVerschiebungStep
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)

/-- Composition order agrees with successive Frobenius scalar extensions. -/
def twistedCoefficientPower : ℕ → W →+* W
  | 0 => RingHom.id W
  | n + 1 => (twistedCoefficientPower n).comp σ

theorem twistedCoefficientPower_zero : twistedCoefficientPower W σ 0 = RingHom.id W := rfl

theorem twistedCoefficientPower_succ (n : ℕ) :
    twistedCoefficientPower W σ (n+1) = (twistedCoefficientPower W σ n).comp σ := rfl

variable (P : Type uP) [AddCommGroup P] [Module W P]

def ringHomTensorIdentityUnit :
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
    letI := ringHomTensorTargetModule W W (RingHom.id W) P
    P →ₗ[W] ringHomTensorCarrier W W (RingHom.id W) P := by
  letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
  letI := ringHomTensorTargetModule W W (RingHom.id W) P
  letI := (RingHom.id W).toAlgebra
  exact (TensorProduct.lid W P).symm.toLinearMap

theorem ringHomTensorIdentityUnit_apply (x : P) :
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
    letI := ringHomTensorTargetModule W W (RingHom.id W) P
    ringHomTensorIdentityUnit W P x = ringHomTensorTmul W W (RingHom.id W) P 1 x := rfl

/-- Genuine dependent iteration through successive coefficient twists. -/
def twistedVerschiebungIterate :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    (P →ₗ[W] ringHomTensorCarrier W W σ P) →
    (n : ℕ) →
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    P →ₗ[W] ringHomTensorCarrier W W (twistedCoefficientPower W σ n) P := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V n
  induction n with
  | zero => exact ringHomTensorIdentityUnit W P
  | succ n ih =>
      letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
      letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
      letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P
      letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P
      exact (twistedVerschiebungStep W σ P (twistedCoefficientPower W σ n) V).comp ih

theorem twistedVerschiebungIterate_zero :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
    letI := ringHomTensorTargetModule W W (RingHom.id W) P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P) (x : P),
      twistedVerschiebungIterate W σ P V 0 x = ringHomTensorTmul W W (RingHom.id W) P 1 x := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W (RingHom.id W) P
  letI := ringHomTensorTargetModule W W (RingHom.id W) P
  intro V x
  rfl

theorem twistedVerschiebungIterate_succ (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P
    letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P
    ∀ x : P,
      twistedVerschiebungIterate W σ P V (n+1) x =
        twistedVerschiebungStep W σ P (twistedCoefficientPower W σ n) V
          (twistedVerschiebungIterate W σ P V n x) := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
  letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
  letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P
  letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P
  intro x
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedCoefficientPower
#print axioms VasiuICM.twistedCoefficientPower
#check @VasiuICM.twistedCoefficientPower_zero
#print axioms VasiuICM.twistedCoefficientPower_zero
#check @VasiuICM.twistedCoefficientPower_succ
#print axioms VasiuICM.twistedCoefficientPower_succ
#check @VasiuICM.ringHomTensorIdentityUnit
#print axioms VasiuICM.ringHomTensorIdentityUnit
#check @VasiuICM.ringHomTensorIdentityUnit_apply
#print axioms VasiuICM.ringHomTensorIdentityUnit_apply
#check @VasiuICM.twistedVerschiebungIterate
#print axioms VasiuICM.twistedVerschiebungIterate
#check @VasiuICM.twistedVerschiebungIterate_zero
#print axioms VasiuICM.twistedVerschiebungIterate_zero
#check @VasiuICM.twistedVerschiebungIterate_succ
#print axioms VasiuICM.twistedVerschiebungIterate_succ
