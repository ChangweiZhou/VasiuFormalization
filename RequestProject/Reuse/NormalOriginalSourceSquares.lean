import RequestProject.Reuse.NormalOriginalSourceReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)
  (P : Type*) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap r J = I)

theorem normalOriginalSourceQReduction_equiv
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ
      (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q) =
      idealNormalSubmoduleReduction A B r I J l t hIJ q := by
  apply Subtype.ext
  change finiteCoordinateReduction A B r l t (e.symm (e (q : (l → A) × (t → A)))) = _
  rw [e.symm_apply_apply]
  rfl

theorem normalOriginalSource_divided_square (σ : A →+* A) (τ : B →+* B)
    (DA : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] ((l → A) × (t → A)))
    (DB : LinearMap.range (idealNormalInclusion B J l t) →ₛₗ[τ] ((l → B) × (t → B)))
    (D : Q →ₛₗ[σ] P)
    (he : ∀ q, e (DA q) = D (normalCoordinateSubmoduleEquiv A P I l t Q e hQ q))
    (hr : ∀ q, finiteCoordinateReduction A B r l t (DA q) = DB (idealNormalSubmoduleReduction A B r I J l t hIJ q))
    (q : Q) :
    normalOriginalSourceReduction A B r l t P e (D q) =
      DB (normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ q) := by
  obtain ⟨v,rfl⟩ := (normalCoordinateSubmoduleEquiv A P I l t Q e hQ).surjective q
  rw [normalOriginalSourceQReduction_equiv, ← he]
  change finiteCoordinateReduction A B r l t (e.symm (e (DA v))) = _
  rw [e.symm_apply_apply]
  exact hr v

theorem normalOriginalSource_frobenius_square (σ : A →+* A) (τ : B →+* B)
    (FA : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
    (FB : ((l → B) × (t → B)) →ₛₗ[τ] ((l → B) × (t → B)))
    (F : P →ₛₗ[σ] P) (he : ∀ v, e (FA v) = F (e v))
    (hr : ∀ v, finiteCoordinateReduction A B r l t (FA v) = FB (finiteCoordinateReduction A B r l t v))
    (v : P) :
    normalOriginalSourceReduction A B r l t P e (F v) = FB (normalOriginalSourceReduction A B r l t P e v) := by
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [← he]
  change finiteCoordinateReduction A B r l t (e.symm (e (FA w))) = FB (finiteCoordinateReduction A B r l t (e.symm (e w)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact hr w

end VasiuICM
