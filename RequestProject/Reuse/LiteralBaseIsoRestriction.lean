import Mathlib.AlgebraicGeometry.Pullbacks

/-! Restriction along a genuine base isomorphism on literal pullback carriers. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X B C D : Scheme} (p : X ⟶ B) (u : C ⟶ B) (v : D ⟶ B)
  (e : C ≅ D) (h : e.hom ≫ v = u)

def literalBaseIsoRestriction : pullback p u ≅ pullback p v :=
  asIso (pullback.map p u p v (𝟙 X) e.hom (𝟙 B) (by simp) (by simpa using! h.symm))

@[reassoc] theorem literalBaseIsoRestriction_fst :
    (literalBaseIsoRestriction p u v e h).hom ≫ pullback.fst p v = pullback.fst p u := by
  simp only [literalBaseIsoRestriction, asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id]

@[reassoc] theorem literalBaseIsoRestriction_snd :
    (literalBaseIsoRestriction p u v e h).hom ≫ pullback.snd p v = pullback.snd p u ≫ e.hom := by
  simp only [literalBaseIsoRestriction, asIso_hom, pullback.map, pullback.lift_snd]

theorem literalBaseIsoRestriction_readback {Z : Scheme}
    (q : Z ⟶ pullback p u) (r : Z ⟶ pullback p v)
    (hx : q ≫ pullback.fst p u = r ≫ pullback.fst p v)
    (hb : q ≫ pullback.snd p u ≫ e.hom = r ≫ pullback.snd p v) :
    q ≫ (literalBaseIsoRestriction p u v e h).hom = r := by
  apply pullback.hom_ext
  · rw [Category.assoc,literalBaseIsoRestriction_fst]
    exact hx
  · rw [Category.assoc,literalBaseIsoRestriction_snd]
    exact hb
end VasiuICM
#print axioms VasiuICM.literalBaseIsoRestriction
#print axioms VasiuICM.literalBaseIsoRestriction_readback
