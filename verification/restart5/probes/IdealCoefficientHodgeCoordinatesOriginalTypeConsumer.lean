import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
noncomputable section
open TensorProduct
namespace IdealCoefficientHodgeCoordinatesOriginalConsumer
open VasiuICM
universe uR uS uC uL uT uP
variable (R : Type uR) [CommRing R]
  (C : Type uC) [AddCommGroup C] [Module R C]
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (t → R)) ≃ₗ[R] P)

def consume_normalCoefficientTensorEquiv : C ⊗[R] P ≃ₗ[R] ((l → C) × (t → C)) := by
  exact VasiuICM.normalCoefficientTensorEquiv R C l t P e

theorem consume_normalCoefficientTensorEquiv_tmul (c : C) (x : P) :
    normalCoefficientTensorEquiv R C l t P e (c ⊗ₜ[R] x) =
      (fun a => (e.symm x).1 a • c, fun b => (e.symm x).2 b • c) := by
  exact VasiuICM.normalCoefficientTensorEquiv_tmul R C l t P e c x

variable (S : Type uS) [CommRing S] (f : R →+* S) (K : Ideal S)

def consume_idealCoefficientTensorInclusion :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    K ⊗[R] P →ₗ[R] S ⊗[R] P := by
  exact VasiuICM.idealCoefficientTensorInclusion R P S f K

theorem consume_idealCoefficientTensorInclusion_tmul (k : K) (x : P) :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    idealCoefficientTensorInclusion R P S f K (k ⊗ₜ[R] x) = (k : S) ⊗ₜ[R] x := by
  exact VasiuICM.idealCoefficientTensorInclusion_tmul R P S f K k x

def consume_idealCoefficientCoordinatesInclusion :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    ((l → K) × (t → K)) →ₗ[R] ((l → S) × (t → S)) := by
  exact VasiuICM.idealCoefficientCoordinatesInclusion R l t S f K

theorem consume_idealCoefficientTensor_coordinates :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    ∀ z : K ⊗[R] P,
      normalOriginalSourceBaseChange R S f l t P e
        (idealCoefficientTensorInclusion R P S f K z) =
      idealCoefficientCoordinatesInclusion R l t S f K
        (normalCoefficientTensorEquiv R K l t P e z) := by
  exact VasiuICM.idealCoefficientTensor_coordinates R l t P e S f K

include e in
theorem consume_idealCoefficientTensorInclusion_injective :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    Function.Injective (idealCoefficientTensorInclusion R P S f K) := by
  exact VasiuICM.idealCoefficientTensorInclusion_injective R l t P e S f K

variable (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
theorem consume_idealCoefficientTensor_hodge_mem :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    letI := ringHomTensorAddCommGroup R S f Q;
    letI := ringHomTensorTargetModule R S f Q;
    letI := ringHomTensorAddCommGroup R S f P;
    letI := ringHomTensorTargetModule R S f P;
    ∀ z : K ⊗[R] P,
      idealCoefficientTensorInclusion R P S f K z ∈
        (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔
          J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) ↔
      ∀ b : t, ((normalCoefficientTensorEquiv R K l t P e z).2 b : S) ∈ J := by
  exact VasiuICM.idealCoefficientTensor_hodge_mem R l t P e S f K I J Q hQ hIJ

end IdealCoefficientHodgeCoordinatesOriginalConsumer
