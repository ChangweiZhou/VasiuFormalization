import RequestProject.Reuse.NormalOriginalSourceMorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B) (hr : Function.Surjective r)
  (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)

include hr in
theorem normalOriginalSourceMorphismReduction_id :
    normalOriginalSourceMorphismReduction A B r l t l t P P e e (LinearMap.id : P →ₗ[A] P) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := normalOriginalSourceReduction_surjective A B r l t P e hr v
  exact normalOriginalSourceMorphismReduction_readback A B r l t l t P P e e LinearMap.id w

variable (l' t' l'' t'' : Type*) [Fintype l'] [Fintype t']
  (P' P'' : Type*) [AddCommGroup P'] [Module A P'] [AddCommGroup P''] [Module A P'']
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (e'' : ((l'' → A) × (t'' → A)) ≃ₗ[A] P'')

include hr in
theorem normalOriginalSourceMorphismReduction_comp (g : P →ₗ[A] P') (h : P' →ₗ[A] P'') :
    normalOriginalSourceMorphismReduction A B r l t l'' t'' P P'' e e'' (h.comp g) =
      (normalOriginalSourceMorphismReduction A B r l' t' l'' t'' P' P'' e' e'' h).comp
        (normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g) := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := normalOriginalSourceReduction_surjective A B r l t P e hr v
  change normalOriginalSourceMorphismReduction A B r l t l'' t'' P P'' e e'' (h.comp g)
    (normalOriginalSourceReduction A B r l t P e w) =
    normalOriginalSourceMorphismReduction A B r l' t' l'' t'' P' P'' e' e'' h
      (normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g
        (normalOriginalSourceReduction A B r l t P e w))
  rw [normalOriginalSourceMorphismReduction_readback,
    normalOriginalSourceMorphismReduction_readback, normalOriginalSourceMorphismReduction_readback]
  rfl

end VasiuICM
