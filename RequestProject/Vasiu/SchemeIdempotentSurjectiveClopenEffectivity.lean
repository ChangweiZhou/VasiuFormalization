import RequestProject.Vasiu.SchemeIdempotentsClosedThickening

/-! A literal global-idempotent lifting statement produces literal clopen
lifting along the same scheme morphism. No surjectivity or embedding property
of the scheme morphism is required. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem scheme_clopenEffectivity_of_idempotent_surjective
    {X Y : Scheme.{u}} (f : Y ⟶ X)
    (h : Function.Surjective (schemeGlobalIdempotentPullback f)) :
    ∀ W : Set Y, IsClopen W →
      ∃ U : Set X, IsClopen U ∧ f ⁻¹' U = W := by
  intro W hW
  let WO : Y.Opens := ⟨W, hW.2⟩
  obtain ⟨e, he, hbasic⟩ := (scheme_isClopen_iff_exists_idempotent Y WO).mp hW
  obtain ⟨g, hg⟩ := h ⟨e, he⟩
  refine ⟨X.basicOpen g.1, scheme_idempotent_basicOpen_isClopen X g.1 g.2, ?_⟩
  have heq : f.appTop.hom g.1 = e := congrArg Subtype.val hg
  have hb : f ⁻¹ᵁ X.basicOpen g.1 = WO := by
    rw [f.preimage_basicOpen_top, heq, hbasic]
  exact congrArg (fun O : Y.Opens => (O : Set Y)) hb

theorem scheme_clopenEffectivity_of_idempotent_lift
    {X Y : Scheme.{u}} (f : Y ⟶ X)
    (h : ∀ e : Γ(Y,⊤), IsIdempotentElem e →
      ∃ s : Γ(X,⊤), IsIdempotentElem s ∧ f.appTop.hom s = e) :
    ∀ W : Set Y, IsClopen W →
      ∃ U : Set X, IsClopen U ∧ f ⁻¹' U = W := by
  apply scheme_clopenEffectivity_of_idempotent_surjective f
  intro e
  obtain ⟨s, hs, he⟩ := h e.1 e.2
  exact ⟨⟨s, hs⟩, Subtype.ext he⟩

end VasiuICM
#print axioms VasiuICM.scheme_clopenEffectivity_of_idempotent_surjective
#print axioms VasiuICM.scheme_clopenEffectivity_of_idempotent_lift
