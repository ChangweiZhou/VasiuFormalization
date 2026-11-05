import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
import RequestProject.Reuse.WindowAdditiveOperatorCokernel
import RequestProject.Reuse.ScalarExtensionSemilinear

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)



variable (σ : A →+* A) (τ : B →+* B) (δA : I →ₛₗ[σ] A) (δB : J →ₛₗ[τ] B)
  (θA : A) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a:A))
  (hσ : ∀ a, f (σ a) = τ (f a))
  (hδ : ∀ a : I, f (δA a) = δB (iMap a)) (hθ : f θA = θB)
  (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
  (heD : ∀ q : LinearMap.range (idealNormalInclusion A I l t),
    e (idealNormalSubmoduleDivided A I σ δA l t U q) =
      D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
  (heF : ∀ v : (l → A) × (t → A),
    e (idealNormalFrobenius A σ θA l t U v) = F (e v))


include hQ hIJ hi hσ hδ heD in
theorem normalTensorEnlargedAdditive_range_le :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    (windowAdditiveDifferential Q D).range ≤
      (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U)).range.comap
        (ringHomTensorSemilinear A B f P (ringHomTensorCarrier A B f P) LinearMap.id).toAddMonoidHom := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  rintro x ⟨q,rfl⟩
  refine ⟨normalTensorEnlargedHodgeGenerator A B f J P Q q, ?_⟩
  change normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U (normalTensorEnlargedHodgeGenerator A B f J P Q q) -
      ringHomTensorTmul A B f P 1 (q:P) =
    (ringHomTensorSemilinear A B f P (ringHomTensorCarrier A B f P) LinearMap.id) (D q - (q:P))
  rw [normalTensorEnlargedDivided_generator A B f I J l t P Q e hQ hIJ σ τ δA δB U iMap hi hσ hδ D heD,map_sub]
  rfl

def normalTensorEnlargedAdditiveBaseChange :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    windowAdditiveCokernel Q D →+ windowAdditiveCokernel (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact QuotientAddGroup.map (windowAdditiveDifferential Q D).range
    (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U)).range
    (ringHomTensorSemilinear A B f P (ringHomTensorCarrier A B f P) LinearMap.id).toAddMonoidHom
    (normalTensorEnlargedAdditive_range_le A B f I J l t P Q e hQ hIJ σ τ δA δB U iMap hi hσ hδ D heD)

theorem normalTensorEnlargedAdditiveBaseChange_mk (x : P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalTensorEnlargedAdditiveBaseChange A B f I J l t P Q e hQ hIJ σ τ δA δB U iMap hi hσ hδ D heD
      (QuotientAddGroup.mk' (windowAdditiveDifferential Q D).range x) =
      QuotientAddGroup.mk' (windowAdditiveDifferential (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U)).range
        (ringHomTensorTmul A B f P 1 x) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  rfl

end VasiuICM
