import RequestProject.Vasiu.FreeAbelianOpenSections

/- Narrow generator naturality extraction from arithmetic-cohomology
03b36f2e8cb87677f89b0db236195dbfa1380832,
RequestProject/SheafCohomology/H0SectionsCore.lean,
blob 276fc2cbd6ea84ffb722113eda0079fc539c1246.
The Hom naturality lemmas below are new direct consequences. -/
noncomputable section
universe u v
open CategoryTheory Opposite
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

abbrev freeAbelianOpenMap {U V : C} (f : V ⟶ U) :
    freeAbelianOpen J V ⟶ freeAbelianOpen J U :=
  (presheafToSheaf J _).map (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free)

lemma freeAbelianOpen_map_gen {U V : C} (f : V ⟶ U) :
    ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf J _).map f).hom.app (op V) (gen V) =
      (freeAbelianOpen J U).obj.map f.op (gen U) := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J
    (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free)) (op V)) (FreeAbelianGroup.of (𝟙 V))
  have h2 := ConcreteCategory.congr_hom
    ((toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).naturality f.op) (FreeAbelianGroup.of (𝟙 U))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
  refine h1.symm.trans (Eq.trans ?_ h2)
  -- Mathlib Dec 2026: `congr 1` now goes past the sheafification map, so apply it by hand.
  refine congrArg (ConcreteCategory.hom
    ((toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op V))) ?_
  change FreeAbelianGroup.map _ (FreeAbelianGroup.of _) = FreeAbelianGroup.map _ (FreeAbelianGroup.of _)
  simp only [FreeAbelianGroup.map_of_apply]
  exact congrArg FreeAbelianGroup.of (by simp)


lemma freeAbelianOpenHomEquiv_precomp {U V : C} (f : V ⟶ U)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : freeAbelianOpen J U ⟶ F) :
    freeAbelianOpenHomEquiv V F (freeAbelianOpenMap f ≫ φ) =
      F.obj.map f.op (freeAbelianOpenHomEquiv U F φ) := by
  rw [freeAbelianOpenHomEquiv_apply, freeAbelianOpenHomEquiv_apply]
  change φ.hom.app (op V) ((freeAbelianOpenMap f).hom.app (op V) (gen V)) = _
  erw [freeAbelianOpen_map_gen f]
  exact ConcreteCategory.congr_hom (φ.hom.naturality f.op) (gen U)

lemma freeAbelianOpenHomEquiv_postcomp {U : C}
    {F G : Sheaf J AddCommGrpCat.{v}} (φ : freeAbelianOpen J U ⟶ F) (ψ : F ⟶ G) :
    freeAbelianOpenHomEquiv U G (φ ≫ ψ) =
      ψ.hom.app (op U) (freeAbelianOpenHomEquiv U F φ) := by
  rw [freeAbelianOpenHomEquiv_apply, freeAbelianOpenHomEquiv_apply]
  rfl

end VasiuICM


#print axioms VasiuICM.freeAbelianOpenHomEquiv_precomp
#print axioms VasiuICM.freeAbelianOpenHomEquiv_postcomp
