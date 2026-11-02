import RequestProject.Reuse.LiteralDiagonalBaseRestriction
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
/-- Compose the supplied exact diagonal comparison with the explicit identity base restriction. -/
theorem literalDiagonalComparison_identity
    {X B S : Scheme} (p : X ⟶ B) (u v : S ⟶ B) (h : u = v)
    (e : S ≅ S) (he : e.hom = 𝟙 S) (k : e.hom ≫ u = v)
    (q : pullback p u ≅ pullback p v)
    (hq : q = pullback.congrHom (rfl : p = p) h) :
    q.hom ≫ (literalBaseIsoRestriction p v u e k).hom = 𝟙 _ :=
  (congrArg (fun z : pullback p u ≅ pullback p v =>
    z.hom ≫ (literalBaseIsoRestriction p v u e k).hom) hq).trans
      (literalDiagonalBaseRestriction_identity p u v h e he k)
end VasiuICM
#print axioms VasiuICM.literalDiagonalComparison_identity
