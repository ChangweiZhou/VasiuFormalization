import RequestProject.Reuse.NormalTensorEnlargedTargetOperatorSquares
noncomputable section
namespace NormalTensorEnlargedTargetOperatorSquaresConsumer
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

variable (τB : B →+* B) (τC : C →+* C)
  (δB : J →ₛₗ[τB] B) (δC : K →ₛₗ[τC] C) (θB : B) (θC : C)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (hgf : ∀ a, g (f a) = h a)
  (hτ : ∀ b, g (τB b) = τC (g b))
  (iMap : J → K) (hi : ∀ a : J, (iMap a : C) = g (a:B))
  (hδ : ∀ a : J, g (δB a) = δC (iMap a)) (hθ : g θB = θC)



include hgf hτ hi hδ in
theorem consume_normalTensorEnlargedTargetChange_divided :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h Q
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h Q
    letI := ringHomTensorTargetModule A C h P
    ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)),
    normalTensorTargetChange A B C f g h l t P e (normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τB δB U q) =
      normalTensorEnlargedDivided A C h I K l t P Q e hQ hIK τC δC U
        (normalTensorEnlargedHodgeTargetChange A B C f g h l t P e I J K Q hQ hIJ hIK hJK q) := by
  exact VasiuICM.normalTensorEnlargedTargetChange_divided A B C f g h l t P e I J K Q hQ hIJ hIK hJK τB τC δB δC U hgf hτ iMap hi hδ

include hgf hτ hθ in
theorem consume_normalTensorTargetChange_frobenius :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    ∀ v : ringHomTensorCarrier A B f P,
      normalTensorTargetChange A B C f g h l t P e
        (normalOriginalSourceTensorFrobenius A B f l t P e τB θB U v) =
      normalOriginalSourceTensorFrobenius A C h l t P e τC θC U
        (normalTensorTargetChange A B C f g h l t P e v) := by
  exact VasiuICM.normalTensorTargetChange_frobenius A B C f g h l t P e τB τC θB θC U hgf hτ hθ

end NormalTensorEnlargedTargetOperatorSquaresConsumer
