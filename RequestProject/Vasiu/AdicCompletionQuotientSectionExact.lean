import RequestProject.Vasiu.AdicCompletionSplitImageExact

/-! A literal quotient section makes completion of the original map/quotient
row exact. All construction is performed with symbolic modules so no concrete
Laurent submodule instances need be inferred through a six-map receiver. -/
noncomputable section
universe u
namespace VasiuICM
variable {R M V : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

theorem adicCompletion_exact_of_quotient_section (I : Ideal R) (f : M →ₗ[R] V)
    (s : (V ⧸ f.range) →ₗ[R] V) (hs : ∀ x, f.range.mkQ (s x) = x) :
    Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I f.range.mkQ) := by
  let r : V →ₗ[R] f.range := LinearMap.codRestrict f.range
    (LinearMap.id - s.comp f.range.mkQ) (by
      intro x
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change f.range.mkQ (x - s (f.range.mkQ x)) = 0
      rw [map_sub, hs, sub_self])
  have hsplit : f.range.subtype.comp r + s.comp f.range.mkQ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact sub_add_cancel x (s (f.range.mkQ x))
  have hz : f.range.mkQ.comp f = 0 := by
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
  exact adicCompletion_split_image_exact I f f.range.mkQ f.rangeRestrict f.range.subtype r s
    f.surjective_rangeRestrict rfl hsplit hz

end VasiuICM
#print axioms VasiuICM.adicCompletion_exact_of_quotient_section
