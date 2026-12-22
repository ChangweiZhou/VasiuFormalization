import RequestProject.Reuse.LocalizedRefinedModelReadbacks

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem localizedCommonPatch_original_readback {C E K X Y : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
    (e : pullback p w ≅ Y) (q : Y ⟶ X)
    (hq : e.inv ≫ pullback.fst p w = q) :
    (((localizedRefinedModelFullIso p b v w h) ≪≫ e).inv ≫
      pullback.fst (pullback.snd p b) v) ≫ pullback.fst p b = q := by
  rw [localizedRefinedModel_originalMap]
  simpa only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id] using! hq

end VasiuICM
#print axioms VasiuICM.localizedCommonPatch_original_readback
