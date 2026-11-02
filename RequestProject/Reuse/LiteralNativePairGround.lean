import RequestProject.Reuse.LiteralBaseIsoRestriction

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem literalNativePair_ground
    {X Y C D S T B : Scheme}
    (p : X ⟶ C) (q : Y ⟶ D) (l : S ⟶ C) (r : S ⟶ D) (r' : T ⟶ D)
    (g : C ⟶ B) (h : D ⟶ B)
    (e : pullback p l ≅ pullback q r)
    (he : e.hom ≫ pullback.snd q r = pullback.snd p l)
    (ρ : S ≅ T) (hρ : ρ.hom ≫ r' = r) (hbase : l ≫ g = r ≫ h) :
    pullback.fst p l ≫ (p ≫ g) =
      (e.hom ≫ (literalBaseIsoRestriction q r r' ρ hρ).hom) ≫
        pullback.fst q r' ≫ (q ≫ h) := by
  calc
    _ = pullback.snd p l ≫ (l ≫ g) := by rw [← Category.assoc, pullback.condition, Category.assoc]
    _ = pullback.snd p l ≫ (r ≫ h) := congrArg (fun f => pullback.snd p l ≫ f) hbase
    _ = e.hom ≫ pullback.snd q r ≫ (r ≫ h) :=
      (congrArg (fun f => f ≫ (r ≫ h)) he.symm).trans (Category.assoc _ _ _)
    _ = e.hom ≫ pullback.fst q r ≫ (q ≫ h) := by
      exact congrArg (fun f => e.hom ≫ f)
        ((Category.assoc (pullback.fst q r) q h).symm.trans
          ((congrArg (fun f => f ≫ h) (pullback.condition (f := q) (g := r))).trans
            (Category.assoc (pullback.snd q r) r h))).symm
    _ = _ := by
      simp only [Category.assoc, literalBaseIsoRestriction_fst_assoc]

end VasiuICM
#print axioms VasiuICM.literalNativePair_ground
