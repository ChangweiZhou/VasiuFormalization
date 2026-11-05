import RequestProject.Reuse.NormalTensorEnlargedOperators
noncomputable section
namespace EnlargedOperatorsOriginalConsumer
open VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)



variable (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))

include hQ hIJ in
def consume_normalTensorEnlargedHodgeEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) ≃ₗ[B] LinearMap.range (idealNormalInclusion B J l t) := by
  exact VasiuICM.normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ

include hQ hIJ in
theorem consume_normalTensorEnlargedHodgeEquiv_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)),
      (normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ q : (l → B) × (t → B)) =
        normalOriginalSourceBaseChange A B f l t P e (q : ringHomTensorCarrier A B f P) := by
  exact VasiuICM.normalTensorEnlargedHodgeEquiv_coe A B f I J l t P Q e hQ hIJ

include hQ hIJ in
def consume_normalTensorEnlargedDivided :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₛₗ[τ] ringHomTensorCarrier A B f P := by
  exact VasiuICM.normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U

include hQ hIJ in
theorem consume_normalTensorEnlargedOperators_ideal_action
    (hθ : ∀ a : J, τ (a : B) = θB * δB a) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ∀ (a : J) (v : ringHomTensorCarrier A B f P) (q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P))),
      (q : ringHomTensorCarrier A B f P) = (a : B) • v →
      normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U q = δB a • normalOriginalSourceTensorFrobenius A B f l t P e τ θB U v := by
  exact VasiuICM.normalTensorEnlargedOperators_ideal_action A B f I J l t P Q e hQ hIJ τ δB θB U hθ

include hQ hIJ in
theorem consume_normalTensorEnlargedDivided_span
    (a0 : J) (ha0 : δB a0 = 1) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    Submodule.span B (Set.range (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U)) = ⊤ := by
  exact VasiuICM.normalTensorEnlargedDivided_span A B f I J l t P Q e hQ hIJ τ δB U a0 ha0

end EnlargedOperatorsOriginalConsumer
