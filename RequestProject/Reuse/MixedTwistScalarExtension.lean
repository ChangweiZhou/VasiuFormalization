import RequestProject.Reuse.ScalarExtensionLinearization
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
  (hcomm : f.comp σ = τ.comp f)
  (P : Type uP) [AddCommGroup P] [Module R P]
def mixedTwistScalarExtension :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R σ P;
  letI := ringHomTensorTargetModule R R σ P;
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f;
  (ringHomTensorCarrier R R σ P) →ₗ[R] (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  let η : P →ₛₗ[σ] (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) := {
    toFun := fun x => ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) 1 (ringHomTensorTmul R S f P 1 x)
    map_add' := by
      intro x y
      simp only [ringHomTensorTmul, TensorProduct.tmul_add]
    map_smul' := by
      intro r x
      change ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) 1
          (ringHomTensorTmul R S f P 1 (r • x)) =
        ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) (f (σ r) * 1)
          (ringHomTensorTmul R S f P 1 x)
      rw [← ringHomTensor_balance R S f P r 1 x]
      change ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) 1
          ((f r) • ringHomTensorTmul R S f P 1 x) = _
      rw [← ringHomTensor_balance S S τ (ringHomTensorCarrier R S f P) (f r) 1
        (ringHomTensorTmul R S f P 1 x)]
      have hc : f (σ r) = τ (f r) := congrArg (fun g : R →+* S => g r) hcomm
      rw [hc] }
  exact ringHomTensorLinearization R R σ P (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) η

theorem mixedTwistScalarExtension_tmul :
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P);
  letI := ringHomTensorAddCommGroup R R σ P;
  letI := ringHomTensorTargetModule R R σ P;
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f;
  ∀ (a : R) (x : P),
    mixedTwistScalarExtension R S f σ τ hcomm P (ringHomTensorTmul R R σ P a x) =
      ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) (f a) (ringHomTensorTmul R S f P 1 x) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorTargetModule S S τ (ringHomTensorCarrier R S f P)
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  letI := Module.compHom (ringHomTensorCarrier S S τ (ringHomTensorCarrier R S f P)) f
  intro a x
  change ringHomTensorTmul S S τ (ringHomTensorCarrier R S f P) (f a * 1)
    (ringHomTensorTmul R S f P 1 x) = _
  rw [mul_one]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.mixedTwistScalarExtension
#print axioms VasiuICM.mixedTwistScalarExtension
#check @VasiuICM.mixedTwistScalarExtension_tmul
#print axioms VasiuICM.mixedTwistScalarExtension_tmul
