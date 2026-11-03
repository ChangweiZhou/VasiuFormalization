import RequestProject.Reuse.NormalCoordinateOriginalReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)
  (P : Type*) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap r J = I) (σ : A →+* A) (τ : B →+* B)

theorem normalOriginalReduction_divided_readback
    (hf : Function.Surjective r)
    (DA : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] ((l → A) × (t → A)))
    (DB : LinearMap.range (idealNormalInclusion B J l t) →ₛₗ[τ] ((l → B) × (t → B)))
    (D : Q →ₛₗ[τ] P)
    (hr : ∀ q, finiteCoordinateReduction A B r l t (DA q) =
      DB (idealNormalSubmoduleReduction A B r I J l t hIJ q))
    (ho : ∀ q, normalCoordinateOriginalReduction A B r l t P e (DA q) =
      D (normalCoordinateOriginalQReduction A B r I J l t P Q e hQ hIJ q))
    (q : LinearMap.range (idealNormalInclusion B J l t)) :
    e (DB q) = D (normalCoordinateSubmoduleEquiv B P J l t Q e hQ q) := by
  obtain ⟨v, hv⟩ := normalCoordinateOriginalQReduction_surjective A B r I J l t P Q e hQ hIJ hf
    (normalCoordinateSubmoduleEquiv B P J l t Q e hQ q)
  have hq : idealNormalSubmoduleReduction A B r I J l t hIJ v = q :=
    (normalCoordinateSubmoduleEquiv B P J l t Q e hQ).injective hv
  exact (congrArg e ((hr v).trans (congrArg DB hq))).symm.trans
    ((ho v).trans (congrArg D hv))

theorem normalOriginalReduction_frobenius_readback (hf : Function.Surjective r)
    (FA : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
    (FB : ((l → B) × (t → B)) →ₛₗ[τ] ((l → B) × (t → B)))
    (F : P →ₛₗ[τ] P)
    (hr : ∀ v, finiteCoordinateReduction A B r l t (FA v) = FB (finiteCoordinateReduction A B r l t v))
    (ho : ∀ v, normalCoordinateOriginalReduction A B r l t P e (FA v) =
      F (normalCoordinateOriginalReduction A B r l t P e v)) (v : (l → B) × (t → B)) :
    e (FB v) = F (e v) := by
  obtain ⟨w, hw⟩ := finiteCoordinateReduction_surjective A B r hf l t v
  exact (congrArg e ((hr w).trans (congrArg FB hw))).symm.trans
    ((ho w).trans (congrArg (fun z => F (e z)) hw))

end VasiuICM
