import RequestProject.Reuse.NormalTensorEnlargedHodge
noncomputable section
universe uA uB uL uT uP
namespace EnlargedHodgeOriginalConsumer
open VasiuICM
open TensorProduct
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
theorem consume_normalTensorEnlargedHodge_image :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).map
        (normalOriginalSourceBaseChange A B f l t P e).toLinearMap ⊔
      J • (⊤ : Submodule B ((l → B) × (t → B))) =
        LinearMap.range (idealNormalInclusion B J l t) := by
  exact VasiuICM.normalTensorEnlargedHodge_image A B f I J l t P Q e hQ hIJ

include hQ hIJ in
theorem consume_normalTensorEnlargedHodge_native :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔
      J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))).map
        (normalOriginalSourceBaseChange A B f l t P e).toLinearMap =
      LinearMap.range (idealNormalInclusion B J l t) := by
  exact VasiuICM.normalTensorEnlargedHodge_native A B f I J l t P Q e hQ hIJ

end EnlargedHodgeOriginalConsumer
