import RequestProject.Reuse.RingHomScalarExtensionData
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f g : R →+* S) (h : f = g) (P : Type uP) [AddCommGroup P] [Module R P]
def ringHomTensorCoefficientCongr :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R S g P
  letI := ringHomTensorTargetModule R S g P
  (ringHomTensorCarrier R S f P) ≃ₗ[S] (ringHomTensorCarrier R S g P) := by
  subst g
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  exact LinearEquiv.refl S _

theorem ringHomTensorCoefficientCongr_tmul :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R S g P
  letI := ringHomTensorTargetModule R S g P
  ∀ (s : S) (x : P), ringHomTensorCoefficientCongr R S f g h P (ringHomTensorTmul R S f P s x) =
    ringHomTensorTmul R S g P s x := by
  subst g
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  intro s x
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.ringHomTensorCoefficientCongr
#print axioms VasiuICM.ringHomTensorCoefficientCongr
#check @VasiuICM.ringHomTensorCoefficientCongr_tmul
#print axioms VasiuICM.ringHomTensorCoefficientCongr_tmul
