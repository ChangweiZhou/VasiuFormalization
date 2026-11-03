import RequestProject.Reuse.NormalOriginalSourceQMorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (hr : Function.Surjective r) (hIJ : Ideal.comap r J = I)
  (l t l' t' : Type*) [Fintype l] [Fintype t]
  (P P' : Type*) [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g q ∈ Q')
local notation "QB" => LinearMap.range (idealNormalInclusion B J l t)
local notation "QB'" => LinearMap.range (idealNormalInclusion B J l' t')

theorem normalOriginalSourceQMorphismReduction_readback
    (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g q) (q : Q) :
    normalOriginalSourceQMorphismReduction A B r I J hr hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg
      (normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ q) =
    normalOriginalSourceQReduction A B r I J l' t' P' Q' e' hQ' hIJ (gq q) := by
  apply Subtype.ext
  change normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g
    (normalOriginalSourceReduction A B r l t P e q) =
    normalOriginalSourceReduction A B r l' t' P' e' (gq q : P')
  rw [normalOriginalSourceMorphismReduction_readback, hcoe]

theorem normalOriginalSourceMorphismReduction_divided_square
    (σ : A →+* A) (τ : B →+* B)
    (D : Q →ₛₗ[σ] P) (D' : Q' →ₛₗ[σ] P')
    (DB : QB →ₛₗ[τ] ((l → B) × (t → B)))
    (DB' : QB' →ₛₗ[τ] ((l' → B) × (t' → B)))
    (hD : ∀ q, normalOriginalSourceReduction A B r l t P e (D q) = DB (normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ q))
    (hD' : ∀ q, normalOriginalSourceReduction A B r l' t' P' e' (D' q) = DB' (normalOriginalSourceQReduction A B r I J l' t' P' Q' e' hQ' hIJ q))
    (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g q)
    (hgD : ∀ q, g (D q) = D' (gq q)) (q : QB) :
    normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g (DB q) =
      DB' (normalOriginalSourceQMorphismReduction A B r I J hr hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg q) := by
  obtain ⟨v,rfl⟩ := normalOriginalSourceQReduction_surjective A B r I J l t P Q e hQ hIJ hr q
  rw [← hD, normalOriginalSourceMorphismReduction_readback, hgD, hD', normalOriginalSourceQMorphismReduction_readback A B r I J hr hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg gq hcoe]

include hr in
theorem normalOriginalSourceMorphismReduction_frobenius_square
    (σ : A →+* A) (τ : B →+* B)
    (F : P →ₛₗ[σ] P) (F' : P' →ₛₗ[σ] P')
    (FB : ((l → B) × (t → B)) →ₛₗ[τ] ((l → B) × (t → B)))
    (FB' : ((l' → B) × (t' → B)) →ₛₗ[τ] ((l' → B) × (t' → B)))
    (hF : ∀ v, normalOriginalSourceReduction A B r l t P e (F v) = FB (normalOriginalSourceReduction A B r l t P e v))
    (hF' : ∀ v, normalOriginalSourceReduction A B r l' t' P' e' (F' v) = FB' (normalOriginalSourceReduction A B r l' t' P' e' v))
    (hgF : ∀ v, g (F v) = F' (g v)) (v : (l → B) × (t → B)) :
    normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g (FB v) =
      FB' (normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g v) := by
  obtain ⟨w,rfl⟩ := normalOriginalSourceReduction_surjective A B r l t P e hr v
  rw [← hF, normalOriginalSourceMorphismReduction_readback, hgF, hF', normalOriginalSourceMorphismReduction_readback]

end VasiuICM
