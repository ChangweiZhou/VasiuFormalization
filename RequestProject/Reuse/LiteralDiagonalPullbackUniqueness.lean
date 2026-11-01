import Mathlib.AlgebraicGeometry.Pullbacks

/-! Abstract uniqueness certificate for diagonal overlaps.
Actual scalar equalities, projection readbacks and epimorphisms are supplied
by the existing original-source producers, not postulated for that source. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.LiteralNormalization

/-- On equal actual base legs, the canonical comparison is the equality-induced
pullback iso. Its identification with a produced iso is forced by an epi source. -/
theorem diagonal_iso_eq_congrHom
    {X C T S : Scheme.{u}} (p : X ⟶ C) (b₀ b₁ : T ⟶ C) (hb : b₀ = b₁)
    (q₀ : S ⟶ pullback p b₀) (q₁ : S ⟶ pullback p b₁) [Epi q₀]
    (hx : q₀ ≫ pullback.fst p b₀ = q₁ ≫ pullback.fst p b₁)
    (ht : q₀ ≫ pullback.snd p b₀ = q₁ ≫ pullback.snd p b₁)
    (e : pullback p b₀ ≅ pullback p b₁) (he : q₀ ≫ e.hom = q₁) :
    e = pullback.congrHom (rfl : p = p) hb := by
  have hc : q₀ ≫ (pullback.congrHom (rfl : p = p) hb).hom = q₁ := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.congrHom_hom, pullback.map,
        pullback.lift_fst, Category.comp_id] using hx
    · simpa only [Category.assoc, pullback.congrHom_hom, pullback.map,
        pullback.lift_snd, Category.comp_id] using ht
  apply Iso.ext
  apply (cancel_epi q₀).mp
  exact he.trans hc.symm

end VasiuICM.LiteralNormalization
#print axioms VasiuICM.LiteralNormalization.diagonal_iso_eq_congrHom
