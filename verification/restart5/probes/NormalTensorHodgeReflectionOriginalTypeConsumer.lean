import RequestProject.Reuse.NormalTensorHodgeReflection
noncomputable section
namespace VasiuICM
universe uA uB uC uL uT uP uU uV
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (I : Ideal A) (J : Ideal B) (K : Ideal C) (Q : Submodule A P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J) (hIK : I ≤ Ideal.comap h K)
  (hJK : J ≤ Ideal.comap g K)
set_option pp.universes true
include hQ hIJ hIK hJK in
theorem consume_normalTensorTargetChange_hodge_mem_iff (hreflect : ∀ b : B, g b ∈ K → b ∈ J) :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  ∀ z : ringHomTensorCarrier A B f P,
    normalTensorTargetChange A B C f g h l t P e z ∈ (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) ↔ z ∈ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) := normalTensorTargetChange_hodge_mem_iff A B C f g h l t P e I J K Q hQ hIJ hIK hJK hreflect
variable (U : Type uU) (V : Type uV) [CommRing U] [CommRing V]
  (cB : B →+* U) (cC : C →+* V) (κ : U →+* V)
  (hκ : Function.Injective κ) (hc : cC.comp g = κ.comp cB)
  (hIB : I ≤ Ideal.comap f (RingHom.ker cB))
  (hIC : I ≤ Ideal.comap h (RingHom.ker cC))

include hQ hIB hIC hκ hc in
theorem consume_normalTensorTargetChange_zero_kernel_hodge_mem_iff :
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A C h Q
  letI := ringHomTensorAddCommGroup A C h P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A C h Q
  letI := ringHomTensorTargetModule A C h P
  ∀ z : ringHomTensorCarrier A B f P,
    normalTensorTargetChange A B C f g h l t P e z ∈ (LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ (RingHom.ker cC) • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) ↔ z ∈ (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ (RingHom.ker cB) • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) := normalTensorTargetChange_zero_kernel_hodge_mem_iff A B C f g h l t P e I Q hQ U V cB cC κ hκ hc hIB hIC
end VasiuICM
