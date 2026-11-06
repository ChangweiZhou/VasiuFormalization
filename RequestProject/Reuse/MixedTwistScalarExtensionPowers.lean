import RequestProject.Reuse.MixedTwistScalarExtension
import RequestProject.Reuse.TwistedVerschiebungIteration
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
include hcomm
theorem twistedCoefficientPower_commutes (n : ℕ) :
    f.comp (twistedCoefficientPower R σ n) = (twistedCoefficientPower S τ n).comp f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply RingHom.ext
      intro r
      change f (twistedCoefficientPower R σ n (σ r)) =
        twistedCoefficientPower S τ n (τ (f r))
      have hi : f (twistedCoefficientPower R σ n (σ r)) =
          twistedCoefficientPower S τ n (f (σ r)) :=
        congrArg (fun g : R →+* S => g (σ r)) ih
      have hc : f (σ r) = τ (f r) := congrArg (fun g : R →+* S => g r) hcomm
      rw [hi, hc]
variable (P : Type uP) [AddCommGroup P] [Module R P]
def mixedTwistScalarExtensionPower (n : ℕ) :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P;
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P;
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f;
  (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) →ₗ[R] (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f
  exact mixedTwistScalarExtension R S f (twistedCoefficientPower R σ n) (twistedCoefficientPower S τ n)
    (twistedCoefficientPower_commutes R S f σ τ hcomm n) P
theorem mixedTwistScalarExtensionPower_tmul (n : ℕ) :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P;
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P;
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f;
  ∀ (a : R) (x : P),
    mixedTwistScalarExtensionPower R S f σ τ hcomm P n (ringHomTensorTmul R R (twistedCoefficientPower R σ n) P a x) =
      ringHomTensorTmul S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P) (f a) (ringHomTensorTmul R S f P 1 x) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := Module.compHom (ringHomTensorCarrier S S (twistedCoefficientPower S τ n) (ringHomTensorCarrier R S f P)) f
  intro a x
  exact mixedTwistScalarExtension_tmul R S f (twistedCoefficientPower R σ n) (twistedCoefficientPower S τ n)
    (twistedCoefficientPower_commutes R S f σ τ hcomm n) P a x
end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedCoefficientPower_commutes
#print axioms VasiuICM.twistedCoefficientPower_commutes
#check @VasiuICM.mixedTwistScalarExtensionPower
#print axioms VasiuICM.mixedTwistScalarExtensionPower
#check @VasiuICM.mixedTwistScalarExtensionPower_tmul
#print axioms VasiuICM.mixedTwistScalarExtensionPower_tmul
