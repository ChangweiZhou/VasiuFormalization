import RequestProject.Reuse.IdealCoefficientRelativeHodgeNaturality
import RequestProject.Reuse.NormalTensorTargetChange

noncomputable section
open TensorProduct
namespace VasiuICM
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

theorem idealCoefficientChangeTensor_inclusion :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorTargetModule R T h P;
  ∀ z : K ⊗[R] P,
    (idealCoefficientTensorInclusion R P T h KT) ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z) = (normalTensorTargetChange R S T f g h l n P e) ((idealCoefficientTensorInclusion R P S f K) z) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R T h P
  letI := ringHomTensorTargetModule R T h P
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k x =>
    change ringHomTensorTmul R T h P (g (k : S)) x =
      (normalTensorTargetChange R S T f g h l n P e) (ringHomTensorTmul R S f P (k : S) x)
    exact (normalTensorTargetChange_tmul R S T f g h l n P e hgf k x).symm
  | add x y hx hy => simp only [map_add, hx, hy]

theorem idealCoefficientRelativeHodgeMap_inclusion :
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
  ∀ z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)),
    (idealCoefficientTensorInclusion R P T h KT) ((idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) z) = (normalTensorTargetChange R S T f g h l n P e) ((idealCoefficientTensorInclusion R P S f K) z) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  letI := Module.compHom ↥(KT ⊓ JT) h
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R T h Q
  letI := ringHomTensorTargetModule R T h Q
  letI := ringHomTensorAddCommGroup R T h P
  letI := ringHomTensorSourceModule R T h P
  letI := ringHomTensorTargetModule R T h P
  intro z
  exact idealCoefficientChangeTensor_inclusion R l n P e S T f g h hgf K KT hK z

end VasiuICM
