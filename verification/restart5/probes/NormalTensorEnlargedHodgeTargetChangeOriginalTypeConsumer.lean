import RequestProject.Reuse.NormalTensorEnlargedHodgeTargetChange
noncomputable section
namespace NormalTensorEnlargedHodgeTargetChangeConsumer
open VasiuICM
universe uA uB uC uL uT uP
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

variable (I : Ideal A) (J : Ideal B) (K : Ideal C) (Q : Submodule A P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J) (hIK : I ≤ Ideal.comap h K)
  (hJK : J ≤ Ideal.comap g K)

/-- The actual changing-target map on enlarged Hodge submodules. -/

def consume_normalTensorEnlargedHodgeTargetChange :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[g] ↥((LinearMap.range (ringHomTensorMap A C h Q P Q.subtype) ⊔ K • (⊤ : Submodule C (ringHomTensorCarrier A C h P))) : Submodule C (ringHomTensorCarrier A C h P)) := by
  exact VasiuICM.normalTensorEnlargedHodgeTargetChange A B C f g h l t P e I J K Q hQ hIJ hIK hJK

theorem consume_normalTensorEnlargedHodgeTargetChange_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)),
      (normalTensorEnlargedHodgeTargetChange A B C f g h l t P e I J K Q hQ hIJ hIK hJK q : ringHomTensorCarrier A C h P) =
        normalTensorTargetChange A B C f g h l t P e (q : ringHomTensorCarrier A B f P) := by
  exact VasiuICM.normalTensorEnlargedHodgeTargetChange_coe A B C f g h l t P e I J K Q hQ hIJ hIK hJK

theorem consume_normalTensorEnlargedHodgeTargetChange_generator (hgf : ∀ a, g (f a) = h a) (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    normalTensorEnlargedHodgeTargetChange A B C f g h l t P e I J K Q hQ hIJ hIK hJK
      (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
        normalTensorEnlargedHodgeGenerator A C h K P Q q := by
  exact VasiuICM.normalTensorEnlargedHodgeTargetChange_generator A B C f g h l t P e I J K Q hQ hIJ hIK hJK hgf q

end NormalTensorEnlargedHodgeTargetChangeConsumer
