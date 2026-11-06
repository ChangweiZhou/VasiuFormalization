import RequestProject.Reuse.RingHomTensorCoefficientCongr
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uR uS uP
variable (R : Type uR) (S : Type uS) [CommRing R] [CommRing S]
  (f g : R →+* S) (h : f = g) (P : Type uP) [AddCommGroup P] [Module R P]
def consume_ringHomTensorCoefficientCongr :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R S g P
  letI := ringHomTensorTargetModule R S g P
  (ringHomTensorCarrier R S f P) ≃ₗ[S] (ringHomTensorCarrier R S g P) := by
  exact ringHomTensorCoefficientCongr R S f g h P

def consume_ringHomTensorCoefficientCongr_tmul :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R S g P
  letI := ringHomTensorTargetModule R S g P
  ∀ (s : S) (x : P), ringHomTensorCoefficientCongr R S f g h P (ringHomTensorTmul R S f P s x) =
    ringHomTensorTmul R S g P s x := by
  exact ringHomTensorCoefficientCongr_tmul R S f g h P

def reconstruct_ringHomTensorCoefficientCongr :
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R S g P
  letI := ringHomTensorTargetModule R S g P
  (ringHomTensorCarrier R S f P) ≃ₗ[S] (ringHomTensorCarrier R S g P) := by
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R S g P
  letI := ringHomTensorTargetModule R S g P
  exact {
    toFun := (ringHomTensorCoefficientCongr R S f g h P)
    invFun := (ringHomTensorCoefficientCongr R S f g h P).symm
    left_inv := (ringHomTensorCoefficientCongr R S f g h P).left_inv
    right_inv := (ringHomTensorCoefficientCongr R S f g h P).right_inv
    map_add' := (ringHomTensorCoefficientCongr R S f g h P).map_add
    map_smul' := (ringHomTensorCoefficientCongr R S f g h P).map_smul }
end VasiuICM
