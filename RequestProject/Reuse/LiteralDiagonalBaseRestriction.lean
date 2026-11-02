import RequestProject.Reuse.LiteralBaseIsoRestriction

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem literalDiagonalBaseRestriction_identity
    {X B S : Scheme} (p : X ⟶ B) (u v : S ⟶ B) (h : u = v)
    (e : S ≅ S) (he : e.hom = 𝟙 S) (k : e.hom ≫ u = v) :
    (pullback.congrHom (rfl : p = p) h).hom ≫
      (literalBaseIsoRestriction p v u e k).hom = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, literalBaseIsoRestriction_fst,
      pullback.congrHom_hom, pullback.map, pullback.lift_fst,
      Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, literalBaseIsoRestriction_snd, he,
      Category.comp_id, pullback.congrHom_hom, pullback.map,
      pullback.lift_snd, Category.id_comp]

end VasiuICM
#print axioms VasiuICM.literalDiagonalBaseRestriction_identity
