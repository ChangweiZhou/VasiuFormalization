import RequestProject.Vasiu.SchemeClopenIdempotent

/-! Uniqueness in the actual scheme clopen/global-idempotent correspondence.
The argument is on the actual local stalk rings and works for nonreduced schemes. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

private theorem local_idempotent_zero_of_nonunit {R : Type u} [CommRing R] [IsLocalRing R]
    (e : R) (he : IsIdempotentElem e) (hne : ¬ IsUnit e) : e = 0 := by
  have hu : IsUnit (e + (1-e)) := by
    rw [add_comm,sub_add_cancel]
    exact isUnit_one
  have h1 : IsUnit (1-e) := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_left hne
  have h : 1-e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit h1).mp he.one_sub
  exact sub_eq_self.mp h

theorem scheme_basicOpen_injective_on_idempotents (X : Scheme.{u})
    {e f : Γ(X,⊤)} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : X.basicOpen e = X.basicOpen f) : e = f := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  let g := (X.presheaf.germ ⊤ x hx).hom
  have he' : IsIdempotentElem (g e) := he.map g
  have hf' : IsIdempotentElem (g f) := hf.map g
  by_cases hxe : x ∈ X.basicOpen e
  · have hxf : x ∈ X.basicOpen f := h ▸ hxe
    have hue : IsUnit (g e) := (X.mem_basicOpen e x hx).mp hxe
    have huf : IsUnit (g f) := (X.mem_basicOpen f x hx).mp hxf
    exact ((IsIdempotentElem.iff_eq_one_of_isUnit hue).mp he').trans
      ((IsIdempotentElem.iff_eq_one_of_isUnit huf).mp hf').symm
  · have hxf : x ∉ X.basicOpen f := by simpa only [h] using! hxe
    have hne : ¬ IsUnit (g e) := by
      intro hu
      exact hxe ((X.mem_basicOpen e x hx).mpr hu)
    have hnf : ¬ IsUnit (g f) := by
      intro hu
      exact hxf ((X.mem_basicOpen f x hx).mpr hu)
    exact (local_idempotent_zero_of_nonunit (g e) he' hne).trans
      (local_idempotent_zero_of_nonunit (g f) hf' hnf).symm

theorem scheme_isClopen_iff_existsUnique_idempotent (X : Scheme.{u}) (U : X.Opens) :
    IsClopen (U : Set X) ↔ ∃! e : Γ(X,⊤), IsIdempotentElem e ∧ X.basicOpen e = U := by
  constructor
  · intro hU
    obtain ⟨e,he,hbasic⟩ := (scheme_isClopen_iff_exists_idempotent X U).mp hU
    refine ⟨e,⟨he,hbasic⟩,?_⟩
    intro f hf
    exact scheme_basicOpen_injective_on_idempotents X hf.1 he (hf.2.trans hbasic.symm)
  · rintro ⟨e,he,_⟩
    exact (scheme_isClopen_iff_exists_idempotent X U).mpr ⟨e,he⟩

end VasiuICM
#print axioms VasiuICM.scheme_isClopen_iff_existsUnique_idempotent
