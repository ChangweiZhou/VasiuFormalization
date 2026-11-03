import RequestProject.Reuse.IdealNormalSubmoduleReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (σ : A →+* A) (τ : B →+* B)
  (F1 : I →ₛₗ[σ] A) (G1 : J →ₛₗ[τ] B) (l t : Type*)

theorem idealNormalSubmoduleDivided_reduction_all
    (hIJ : Ideal.comap f J = I) (iMap : I → J) (hi : ∀ a : I, (iMap a : B) = f (a : A))
    (hσ : ∀ a, f (σ a) = τ (f a)) (hF1 : ∀ a : I, f (F1 a) = G1 (iMap a))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (V : ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)))
    (hU : ∀ v, finiteCoordinateReduction A B f l t (U v) = V (finiteCoordinateReduction A B f l t v))
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    finiteCoordinateReduction A B f l t (idealNormalSubmoduleDivided A I σ F1 l t U q) =
      idealNormalSubmoduleDivided B J τ G1 l t V (idealNormalSubmoduleReduction A B f I J l t hIJ q) := by
  obtain ⟨v,rfl⟩ := (idealNormalCoordinateEquiv A I l t).surjective q
  rw [idealNormalSubmoduleReduction_coordinate A B f I J l t hIJ iMap hi]
  exact idealNormalSubmoduleDivided_reduction A B f I J σ τ F1 G1 l t iMap hσ hF1 U V hU v

end VasiuICM
