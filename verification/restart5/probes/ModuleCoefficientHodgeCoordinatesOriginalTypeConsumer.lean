import RequestProject.Reuse.ModuleCoefficientHodgeCoordinates
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uC uL uN uP
variable (R : Type uR) [CommRing R]
  (C : Type uC) [AddCommGroup C] [Module R C]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)
  (S : Type uS) [CommRing S] (f : R →+* S)

example :
  letI := Module.compHom S f
  ∀ (κ : C →ₗ[R] S) (z : C ⊗[R] P),
  normalOriginalSourceBaseChange R S f l n P e (κ.rTensor P z) =
    (fun a => κ ((normalCoefficientTensorEquiv R C l n P e z).1 a), fun a => κ ((normalCoefficientTensorEquiv R C l n P e z).2 a)) := by
  letI := Module.compHom S f
  exact moduleCoefficientTensor_coordinates R C l n P e S f

variable (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
example :
  letI := Module.compHom S f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  ∀ (κ : C →ₗ[R] S) (z : C ⊗[R] P),
  κ.rTensor P z ∈ (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔
    J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) ↔
  ∀ a : n, κ ((normalCoefficientTensorEquiv R C l n P e z).2 a) ∈ J := by
  letI := Module.compHom S f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  exact moduleCoefficientTensor_hodge_mem R C l n P e S f I J Q hQ hIJ
end VasiuICM
