import RequestProject.Reuse.IdealCoefficientRelativeHodgeEquiv

noncomputable section
open TensorProduct
open VasiuICM
namespace IdealCoefficientRelativeHodgeEquivOriginalConsumer
universe uR uS uL uT uP
variable (R : Type uR) [CommRing R]
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (t → R)) ≃ₗ[R] P)
  (S : Type uS) [CommRing S] (f : R →+* S) (K : Ideal S)
  (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l t))
  (hIJ : I ≤ Ideal.comap f J)

def idealCoefficientRelativeHodgeEquiv_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)) ≃ₗ[R] ((l → K) × (t → ↥(K ⊓ J))) := by
  exact VasiuICM.idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ

theorem idealCoefficientRelativeHodgeEquiv_fst_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  ∀ z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)), ((idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ) z).1 = (normalCoefficientTensorEquiv R K l t P e z).1 := by
  exact VasiuICM.idealCoefficientRelativeHodgeEquiv_fst R l t P e S f K I J Q hQ hIJ

theorem idealCoefficientRelativeHodgeEquiv_snd_coe_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  ∀ (z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K))) (b : t), (((idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ) z).2 b : S) = ((normalCoefficientTensorEquiv R K l t P e z).2 b : S) := by
  exact VasiuICM.idealCoefficientRelativeHodgeEquiv_snd_coe R l t P e S f K I J Q hQ hIJ

theorem idealCoefficientRelativeHodgeEquiv_symm_inclusion_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  ∀ c : ((l → K) × (t → ↥(K ⊓ J))),
    idealCoefficientTensorInclusion R P S f K ((idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ).symm c) =
      (normalOriginalSourceBaseChange R S f l t P e).symm
        (fun a => (c.1 a : S), fun b => (c.2 b : S)) := by
  exact VasiuICM.idealCoefficientRelativeHodgeEquiv_symm_inclusion R l t P e S f K I J Q hQ hIJ

end IdealCoefficientRelativeHodgeEquivOriginalConsumer
