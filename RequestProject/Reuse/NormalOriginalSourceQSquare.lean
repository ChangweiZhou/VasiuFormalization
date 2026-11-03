import RequestProject.Reuse.NormalOriginalSourceReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (hIJ : Ideal.comap r J = I)
  (l t l' t' : Type*) (P P' : Type*)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))

theorem normalOriginalSourceQSquare
    (f : P →ₗ[A] P') (fq : Q →ₗ[A] Q')
    (g : ((l → B) × (t → B)) →ₗ[B] ((l' → B) × (t' → B)))
    (gq : LinearMap.range (idealNormalInclusion B J l t) →ₗ[B] LinearMap.range (idealNormalInclusion B J l' t'))
    (hf : ∀ q : Q, (fq q : P') = f q)
    (hg : ∀ q : LinearMap.range (idealNormalInclusion B J l t), (gq q : (l' → B) × (t' → B)) = g q)
    (hr : ∀ v, normalOriginalSourceReduction A B r l' t' P' e' (f v) = g (normalOriginalSourceReduction A B r l t P e v))
    (q : Q) :
    normalOriginalSourceQReduction A B r I J l' t' P' Q' e' hQ' hIJ (fq q) =
      gq (normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ q) := by
  apply Subtype.ext
  change normalOriginalSourceReduction A B r l' t' P' e' (fq q : P') =
    (gq (normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ q) : (l' → B) × (t' → B))
  rw [hf, hg]
  exact hr q

end VasiuICM
