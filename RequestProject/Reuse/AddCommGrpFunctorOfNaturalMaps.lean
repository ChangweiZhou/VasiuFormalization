import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.NatIso
noncomputable section
open CategoryTheory
namespace VasiuICM
universe u v w
variable {C : Type u} [Category.{v} C]
  (F : C ⥤ AddCommGrpCat.{w})
  (G : C → AddCommGrpCat.{w})
  (m : ∀ {X Y : C}, (X ⟶ Y) → (G X ⟶ G Y))
  (e : ∀ X, F.obj X ≃+ G X)
  (hn : ∀ {X Y : C} (f : X ⟶ Y) (x : F.obj X),
    e Y ((F.map f).hom x) = (m f).hom (e X x))
include hn in
/-- Independently specified maps inherit identities from the proved naturality square. -/
theorem addCommGrpNaturalMaps_id (X : C) : m (𝟙 X) = 𝟙 (G X) := by
  apply AddCommGrpCat.ext
  intro y
  obtain ⟨x, rfl⟩ := (e X).surjective y
  simpa using! (hn (𝟙 X) x).symm
include hn in
/-- Independently specified maps inherit composition; the maps are not defined by conjugation. -/
theorem addCommGrpNaturalMaps_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    m (f ≫ g) = m f ≫ m g := by
  apply AddCommGrpCat.ext
  intro y
  obtain ⟨x, rfl⟩ := (e X).surjective y
  calc
    (m (f ≫ g)).hom (e X x) = e Z ((F.map (f ≫ g)).hom x) := (hn _ _).symm
    _ = e Z ((F.map g).hom ((F.map f).hom x)) := by simp
    _ = (m g).hom (e Y ((F.map f).hom x)) := hn g _
    _ = (m g).hom ((m f).hom (e X x)) := congrArg (m g).hom (hn f x)
/-- A functor with exactly the supplied objects and independently specified maps. -/
def addCommGrpFunctorOfNaturalMaps : C ⥤ AddCommGrpCat.{w} where
  obj := G
  map := m
  map_id := addCommGrpNaturalMaps_id F G m e hn
  map_comp := fun f g => addCommGrpNaturalMaps_comp F G m e hn f g
/-- The supplied additive equivalences form the derived natural isomorphism. -/
def addCommGrpFunctorOfNaturalMapsIso : F ≅ addCommGrpFunctorOfNaturalMaps F G m e hn :=
  NatIso.ofComponents (fun X => (e X).toAddCommGrpIso) (by
    intro X Y f
    apply AddCommGrpCat.ext
    intro x
    exact hn f x)
end VasiuICM
