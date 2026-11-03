import RequestProject.Reuse.NormalCoordinateOriginalReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)
  (P : Type*) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap r J = I) (σ : A →+* A) (τ : B →+* B)

theorem normalOriginalReduction_divided_square
    (DA : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] ((l → A) × (t → A)))
    (DB : LinearMap.range (idealNormalInclusion B J l t) →ₛₗ[τ] ((l → B) × (t → B)))
    (D : Q →ₛₗ[τ] P)
    (hr : ∀ q, finiteCoordinateReduction A B r l t (DA q) =
      DB (idealNormalSubmoduleReduction A B r I J l t hIJ q))
    (he : ∀ q, e (DB q) = D (normalCoordinateSubmoduleEquiv B P J l t Q e hQ q))
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    normalCoordinateOriginalReduction A B r l t P e (DA q) =
      D (normalCoordinateOriginalQReduction A B r I J l t P Q e hQ hIJ q) :=
  (congrArg e (hr q)).trans (he (idealNormalSubmoduleReduction A B r I J l t hIJ q))

theorem normalOriginalReduction_frobenius_square
    (FA : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
    (FB : ((l → B) × (t → B)) →ₛₗ[τ] ((l → B) × (t → B)))
    (F : P →ₛₗ[τ] P)
    (hr : ∀ v, finiteCoordinateReduction A B r l t (FA v) = FB (finiteCoordinateReduction A B r l t v))
    (he : ∀ v, e (FB v) = F (e v)) (v : (l → A) × (t → A)) :
    normalCoordinateOriginalReduction A B r l t P e (FA v) =
      F (normalCoordinateOriginalReduction A B r l t P e v) :=
  (congrArg e (hr v)).trans (he (finiteCoordinateReduction A B r l t v))

end VasiuICM
