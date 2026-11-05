import RequestProject.Reuse.RingHomCoefficientTensorCoordinates
import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uS uT uC uK uP uL uN
variable (R : Type uR) (S : Type uS) (T : Type uT)
  [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (g : S →+* T)
  (C : Type uC) [AddCommGroup C] [Module R C]
  (K : Type uK) [AddCommGroup K] [Module T K]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (eP : ((l → R) × (n → R)) ≃ₗ[R] P)

example :
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  ∀ eC : C ≃ₗ[R] K,
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  ∀ z : C ⊗[R] P,
  normalCoefficientTensorEquiv S K l n (ringHomTensorCarrier R S i P)
    (normalOriginalSourceBaseChange R S i l n P eP).symm
    (ringHomCoefficientTensorEquiv R S T i g C K P eC z) =
  (fun a => eC ((normalCoefficientTensorEquiv R C l n P eP z).1 a),
   fun a => eC ((normalCoefficientTensorEquiv R C l n P eP z).2 a)) := by
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  intro eC
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  exact ringHomCoefficientTensorEquiv_coordinates R S T i g C K l n P eP eC
end VasiuICM
