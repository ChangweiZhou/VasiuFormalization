import RequestProject.Reuse.IdealCoefficientRelativeHodgeNaturality
noncomputable section
open TensorProduct
namespace VasiuICM
section Generic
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

include e hQ hIJ hIJT hJ in
theorem idealCoefficientChangeTensor_hodge_mem_iff
    (hreflect : ∀ x : K, g x ∈ JT → (x : S) ∈ J) :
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
  ∀ z : K ⊗[R] P, (idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z ∈ (ringHomTensorRelativeHodge R T h P (KT ⊗[R] P) (LinearMap.range (ringHomTensorMap R T h Q P Q.subtype) ⊔ JT • (⊤ : Submodule T (ringHomTensorCarrier R T h P))) (idealCoefficientTensorInclusion R P T h KT)) ↔ z ∈ (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)) := by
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
  constructor
  · intro hz
    apply (idealCoefficientTensor_hodge_mem R l n P e S f K I J Q hQ hIJ z).mpr
    intro b
    have hb := (idealCoefficientTensor_hodge_mem R l n P e T h KT I JT Q hQ hIJT ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z)).mp hz b
    rw [idealCoefficientChangeTensor_coordinates R l n P e S T f g h hgf K KT hK z] at hb
    exact hreflect _ hb
  · intro hz
    exact ((idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) ⟨z, hz⟩).property

end Generic
section ZeroKernel
universe uR uS uT uL uN uP uU uV
variable (R : Type uR) [CommRing R]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)
  (S : Type uS) (T : Type uT) [CommRing S] [CommRing T]
  (f : R →+* S) (g : S →+* T) (h : R →+* T)
  (hgf : ∀ r, g (f r) = h r)
  (U : Type uU) (V : Type uV) [CommRing U] [CommRing V]
  (cS : S →+* U) (cT : T →+* V) (κ : U →+* V)
  (hκ : Function.Injective κ) (hc : cT.comp g = κ.comp cS)
  (K : Ideal S) (KT : Ideal T)
  (hK : K ≤ Ideal.comap g KT) (hJ : (RingHom.ker cS) ≤ Ideal.comap g (RingHom.ker cT))
  (I : Ideal R) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap f (RingHom.ker cS)) (hIJT : I ≤ Ideal.comap h (RingHom.ker cT))

include e hQ hIJ hIJT hJ hκ hc in
theorem idealCoefficientChangeTensor_zero_kernel_hodge_mem_iff :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ (RingHom.ker cS)) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ (RingHom.ker cT)) h;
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
  ∀ z : K ⊗[R] P, (idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z ∈ (ringHomTensorRelativeHodge R T h P (KT ⊗[R] P) (LinearMap.range (ringHomTensorMap R T h Q P Q.subtype) ⊔ (RingHom.ker cT) • (⊤ : Submodule T (ringHomTensorCarrier R T h P))) (idealCoefficientTensorInclusion R P T h KT)) ↔ z ∈ (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ (RingHom.ker cS) • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ (RingHom.ker cS)) f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  letI := Module.compHom ↥(KT ⊓ (RingHom.ker cT)) h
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
  apply idealCoefficientChangeTensor_hodge_mem_iff R l n P e S T f g h hgf K (RingHom.ker cS) KT (RingHom.ker cT) hK hJ I Q hQ hIJ hIJT
  intro x hx
  change cS (x : S) = 0
  apply hκ
  have he := DFunLike.congr_fun hc (x : S)
  change cT (g (x : S)) = κ (cS (x : S)) at he
  exact he.symm.trans ((show cT (g (x : S)) = 0 from hx).trans (map_zero κ).symm)

end ZeroKernel
end VasiuICM
set_option pp.universes true
#check @VasiuICM.idealCoefficientChangeTensor_hodge_mem_iff
#print axioms VasiuICM.idealCoefficientChangeTensor_hodge_mem_iff
#check @VasiuICM.idealCoefficientChangeTensor_zero_kernel_hodge_mem_iff
#print axioms VasiuICM.idealCoefficientChangeTensor_zero_kernel_hodge_mem_iff
