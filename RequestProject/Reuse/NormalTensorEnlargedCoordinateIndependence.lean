import RequestProject.Reuse.NormalTensorEnlargedSemilinearExt

noncomputable section
namespace VasiuICM
universe uA uB uL uT uL2 uT2 uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (hIJ : I ≤ Ideal.comap f J)
  (l : Type uL) (t : Type uT) (l2 : Type uL2) (t2 : Type uT2)
  [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
  (P : Type uP) [AddCommGroup P] [Module A P] (Q : Submodule A P)
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ2 : Q.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion A I l2 t2))
  (τ : B →+* B) (δB : J →ₛₗ[τ] B) (θB : B)
  (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] ((l2 → A) × (t2 → A)))


variable (σ : A →+* A) (δA : I →ₛₗ[σ] A) (θA : A)
  (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a:A))
  (hσ : ∀ a, f (σ a) = τ (f a))
  (hδ : ∀ a : I, f (δA a) = δB (iMap a)) (hθ : f θA = θB)
  (hθB : ∀ a : J, τ (a:B) = θB * δB a)
  (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
  (heD : ∀ q : LinearMap.range (idealNormalInclusion A I l t),
    e (idealNormalSubmoduleDivided A I σ δA l t U q) =
      D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
  (heF : ∀ v : (l → A) × (t → A),
    e (idealNormalFrobenius A σ θA l t U v) = F (e v))
  (heD2 : ∀ q : LinearMap.range (idealNormalInclusion A I l2 t2),
    e2 (idealNormalSubmoduleDivided A I σ δA l2 t2 U2 q) =
      D (normalCoordinateSubmoduleEquiv A P I l2 t2 Q e2 hQ2 q))
  (heF2 : ∀ v : (l2 → A) × (t2 → A),
    e2 (idealNormalFrobenius A σ θA l2 t2 U2 v) = F (e2 v))

include hi hσ hδ hθ hθB heD heF heD2 heF2 in
/-- Both constructed operators are independent of the original normal coordinates. -/
theorem normalTensorEnlargedOperators_coordinate_independent :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorFrobenius A B f l t P e τ θB U =
      normalOriginalSourceTensorFrobenius A B f l2 t2 P e2 τ θB U2 ∧
    normalTensorEnlargedDivided A B f I J l t P Q e hQ hIJ τ δB U =
      normalTensorEnlargedDivided A B f I J l2 t2 P Q e2 hQ2 hIJ τ δB U2 := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply normalTensorEnlargedOperators_unique A B f J P Q τ _ _ _ _ δB
  · intro v
    exact (normalTensorArbitraryFrobenius_tmul_one A B f l t P e σ τ θA θB U hσ hθ F heF v).trans
      (normalTensorArbitraryFrobenius_tmul_one A B f l2 t2 P e2 σ τ θA θB U2 hσ hθ F heF2 v).symm
  · intro q
    exact (normalTensorEnlargedDivided_generator A B f I J l t P Q e hQ hIJ σ τ δA δB U iMap hi hσ hδ D heD q).trans
      (normalTensorEnlargedDivided_generator A B f I J l2 t2 P Q e2 hQ2 hIJ σ τ δA δB U2 iMap hi hσ hδ D heD2 q).symm
  · exact normalTensorEnlargedOperators_ideal_action A B f I J l t P Q e hQ hIJ τ δB θB U hθB
  · exact normalTensorEnlargedOperators_ideal_action A B f I J l2 t2 P Q e2 hQ2 hIJ τ δB θB U2 hθB

end VasiuICM
