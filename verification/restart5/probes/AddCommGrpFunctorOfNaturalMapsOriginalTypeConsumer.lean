import RequestProject.Reuse.AddCommGrpFunctorOfNaturalMaps
noncomputable section
open CategoryTheory
namespace VasiuICM
namespace AddCommGrpFunctorOfNaturalMapsOriginalConsumer
universe u v w
variable {C : Type u} [Category.{v} C]
  (F : C ⥤ AddCommGrpCat.{w})
  (G : C → AddCommGrpCat.{w})
  (m : ∀ {X Y : C}, (X ⟶ Y) → (G X ⟶ G Y))
  (e : ∀ X, F.obj X ≃+ G X)
  (hn : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj X),
    e Y ((F.map f).hom x) = (m f).hom (e X x))

include hn in
theorem addCommGrpNaturalMaps_id_originalType (X : C) : m (𝟙 X) = 𝟙 (G X) := by
  exact VasiuICM.addCommGrpNaturalMaps_id F G m e hn X

include hn in
theorem addCommGrpNaturalMaps_comp_originalType {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : m (f ≫ g) = m f ≫ m g := by
  exact VasiuICM.addCommGrpNaturalMaps_comp F G m e hn f g

include hn in
def addCommGrpFunctorOfNaturalMaps_originalType : C ⥤ AddCommGrpCat.{w} := by
  exact VasiuICM.addCommGrpFunctorOfNaturalMaps F G m e hn

include hn in
def addCommGrpFunctorOfNaturalMapsIso_originalType : F ≅ addCommGrpFunctorOfNaturalMaps F G m e hn := by
  exact VasiuICM.addCommGrpFunctorOfNaturalMapsIso F G m e hn

-- Literal target data, not conjugated map definitions.
example (X : C) : (addCommGrpFunctorOfNaturalMaps F G m e hn).obj X = G X := rfl
example {X Y : C} (f : X ⟶ Y) :
    (addCommGrpFunctorOfNaturalMaps F G m e hn).map f = m f := rfl
example (X : C) :
    (addCommGrpFunctorOfNaturalMapsIso F G m e hn).hom.app X =
      AddCommGrpCat.ofHom (e X).toAddMonoidHom := rfl
example (X : C) :
    (addCommGrpFunctorOfNaturalMapsIso F G m e hn).inv.app X =
      AddCommGrpCat.ofHom (e X).symm.toAddMonoidHom := rfl
example (X : C) :
    (addCommGrpFunctorOfNaturalMapsIso F G m e hn).hom.app X ≫
      (addCommGrpFunctorOfNaturalMapsIso F G m e hn).inv.app X = 𝟙 (F.obj X) := by
  apply AddCommGrpCat.ext
  intro x
  exact (e X).symm_apply_apply x
example (X : C) :
    (addCommGrpFunctorOfNaturalMapsIso F G m e hn).inv.app X ≫
      (addCommGrpFunctorOfNaturalMapsIso F G m e hn).hom.app X = 𝟙 (G X) := by
  apply AddCommGrpCat.ext
  intro x
  exact (e X).apply_symm_apply x
example {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (addCommGrpFunctorOfNaturalMapsIso F G m e hn).hom.app Y =
      (addCommGrpFunctorOfNaturalMapsIso F G m e hn).hom.app X ≫ m f := by
  exact (addCommGrpFunctorOfNaturalMapsIso F G m e hn).hom.naturality f
example {X Y : C} (f : X ⟶ Y) :
    m f ≫ (addCommGrpFunctorOfNaturalMapsIso F G m e hn).inv.app Y =
      (addCommGrpFunctorOfNaturalMapsIso F G m e hn).inv.app X ≫ F.map f := by
  exact (addCommGrpFunctorOfNaturalMapsIso F G m e hn).inv.naturality f
end AddCommGrpFunctorOfNaturalMapsOriginalConsumer
end VasiuICM
