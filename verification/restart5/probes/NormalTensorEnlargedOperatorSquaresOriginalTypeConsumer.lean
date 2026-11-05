import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
noncomputable section
namespace NormalTensorEnlargedOperatorSquaresConsumer
open VasiuICM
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

def consume_normalTensorEnlargedHodgeGenerator (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) := by
  exact VasiuICM.normalTensorEnlargedHodgeGenerator A B f J P Q q

theorem consume_normalTensorEnlargedHodgeGenerator_normal (q : LinearMap.range (idealNormalInclusion A I l t)) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalTensorEnlargedHodgeEquiv A B f I J l t P Q e hQ hIJ
      (normalTensorEnlargedHodgeGenerator A B f J P Q
        (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q)) =
      idealNormalSubmoduleMap A B f I J l t hIJ q := by
  exact VasiuICM.normalTensorEnlargedHodgeGenerator_normal A B f I J l t P Q e hQ hIJ q

include hQ hIJ hi hσ hδ heD in
theorem consume_normalTensorEnlargedDivided_generator (q : Q) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U
      (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
      ringHomTensorTmul A B f P 1 (D q) := by
  exact VasiuICM.normalTensorEnlargedDivided_generator A B f I J l t P Q e hQ hIJ σ τ δA δB U iMap hi hσ hδ D heD q

include hσ hθ heF in
theorem consume_normalTensorArbitraryFrobenius_tmul_one (v : P) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U (ringHomTensorTmul A B f P 1 v) =
      ringHomTensorTmul A B f P 1 (F v) := by
  exact VasiuICM.normalTensorArbitraryFrobenius_tmul_one A B f l t P e σ τ θA θB U hσ hθ F heF v

end NormalTensorEnlargedOperatorSquaresConsumer
