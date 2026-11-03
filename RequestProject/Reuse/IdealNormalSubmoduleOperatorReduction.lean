import RequestProject.Reuse.IdealNormalOperatorReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (σ : A →+* A) (τ : B →+* B)
  (F1 : I →ₛₗ[σ] A) (G1 : J →ₛₗ[τ] B) (l t : Type*)

theorem idealNormalSubmoduleDivided_reduction (iMap : I → J)
    (hσ : ∀ a, f (σ a) = τ (f a)) (hF1 : ∀ a : I, f (F1 a) = G1 (iMap a))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (V : ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)))
    (hU : ∀ v, finiteCoordinateReduction A B f l t (U v) = V (finiteCoordinateReduction A B f l t v))
    (v : (l → A) × (t → I)) :
    finiteCoordinateReduction A B f l t
      (idealNormalSubmoduleDivided A I σ F1 l t U (idealNormalCoordinateEquiv A I l t v)) =
      idealNormalSubmoduleDivided B J τ G1 l t V
        (idealNormalCoordinateEquiv B J l t (idealNormalCoordinateReduction A B f I J l t iMap v)) := by
  rw [idealNormalSubmoduleDivided_coordinate,idealNormalSubmoduleDivided_coordinate]
  exact idealNormalDivided_reduction A B f I J σ τ F1 G1 l t iMap hσ hF1 U V hU v

end VasiuICM
