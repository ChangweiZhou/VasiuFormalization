import RequestProject.Reuse.IdealCoefficientRelativeHodgeNaturality

noncomputable section
open TensorProduct
open VasiuICM
namespace IdealCoefficientRelativeHodgeNaturalityOriginalConsumer
universe uR uS uT uL uN uP
variable (R : Type uR) [CommRing R]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)
  (S : Type uS) (T : Type uT) [CommRing S] [CommRing T]
  (f : R →+* S) (g : S →+* T) (h : R →+* T)
  (hgf : ∀ r, g (f r) = h r)
  (K J : Ideal S) (KT JT : Ideal T)
  (hK : K ≤ Ideal.comap g KT) (hJ : J ≤ Ideal.comap g JT)
  (I : Ideal R) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap f J) (hIJT : I ≤ Ideal.comap h JT)

def idealCoefficientChangeLinear_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  K →ₗ[R] KT := by
  exact VasiuICM.idealCoefficientChangeLinear R S T f g h hgf K KT hK

def idealCoefficientChangeTensor_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  K ⊗[R] P →ₗ[R] KT ⊗[R] P := by
  exact VasiuICM.idealCoefficientChangeTensor R P S T f g h hgf K KT hK

theorem idealCoefficientChangeTensor_coordinates_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  ∀ z : K ⊗[R] P,
    normalCoefficientTensorEquiv R KT l n P e ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z) =
      (fun a => (idealCoefficientChangeLinear R S T f g h hgf K KT hK) ((normalCoefficientTensorEquiv R K l n P e z).1 a),
       fun b => (idealCoefficientChangeLinear R S T f g h hgf K KT hK) ((normalCoefficientTensorEquiv R K l n P e z).2 b)) := by
  exact VasiuICM.idealCoefficientChangeTensor_coordinates R l n P e S T f g h hgf K KT hK

def idealCoefficientRelativeHodgeMap_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ JT) h;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h Q;
  letI := ringHomTensorTargetModule R T h Q;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorSourceModule R T h P;
  letI := ringHomTensorTargetModule R T h P;
  (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)) →ₗ[R] (ringHomTensorRelativeHodge R T h P (KT ⊗[R] P) (LinearMap.range (ringHomTensorMap R T h Q P Q.subtype) ⊔ JT • (⊤ : Submodule T (ringHomTensorCarrier R T h P))) (idealCoefficientTensorInclusion R P T h KT)) := by
  exact VasiuICM.idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT

theorem idealCoefficientRelativeHodgeMap_coordinates_originalType :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ JT) h;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h Q;
  letI := ringHomTensorTargetModule R T h Q;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorSourceModule R T h P;
  letI := ringHomTensorTargetModule R T h P;
  ∀ z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)), (idealCoefficientRelativeHodgeEquiv R l n P e T h KT I JT Q hQ hIJT) ((idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) z) = (idealCoefficientHodgeMap S T g K J KT JT hK hJ l n) ((idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ) z) := by
  exact VasiuICM.idealCoefficientRelativeHodgeMap_coordinates R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT

theorem idealCoefficientRelativeHodgeMap_surjective_originalType
    (hKlift : ∀ y : KT, ∃ x : K, g x = (y : T))
    (hKJlift : ∀ y : ↥(KT ⊓ JT), ∃ x : ↥(K ⊓ J), g x = (y : T)) :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ JT) h;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h Q;
  letI := ringHomTensorTargetModule R T h Q;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorSourceModule R T h P;
  letI := ringHomTensorTargetModule R T h P;
  Function.Surjective (idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) := by
  exact VasiuICM.idealCoefficientRelativeHodgeMap_surjective R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT hKlift hKJlift

end IdealCoefficientRelativeHodgeNaturalityOriginalConsumer
