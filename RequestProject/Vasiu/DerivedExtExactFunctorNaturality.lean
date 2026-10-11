import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Exact-functor transport preserves actual Ext composition

The constructions are the derived-category Ext maps, not an abstract
replacement for cohomology. These identities supply naturality for the
restriction maps used on the original module sheaves.
-/

noncomputable section
universe u v u' v' w w'
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The exact derived functor preserves the Yoneda composition. -/
theorem mapExactFunctor_comp {X Y Z : C} {a b c : ℕ}
    (e : Ext.{w} X Y a) (f : Ext.{w} Y Z b) (h : a + b = c) :
    (e.comp f h).mapExactFunctor F =
      (e.mapExactFunctor F).comp (f.mapExactFunctor F) h := by
  exact (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
    (ComplexShape.up ℤ)).smallShiftedHomMap_comp
      ((F.mapCochainComplexSingleFunctor 0).app X)
      ((F.mapCochainComplexSingleFunctor 0).app Y)
      ((F.mapCochainComplexSingleFunctor 0).app Z) e f (by omega)

/-- In degree zero, the derived map is the original functor on morphisms. -/
@[simp] theorem mapExactFunctor_mk₀ {X Y : C} (f : X ⟶ Y) :
    (Ext.mk₀ f).mapExactFunctor F = Ext.mk₀ (F.map f) := by
  dsimp only [Ext.mapExactFunctor, Ext.mk₀]
  rw [CategoryTheory.LocalizerMorphism.smallShiftedHomMap_mk₀]
  congr 1
  exact NatIso.naturality_2 (F.mapCochainComplexSingleFunctor 0).symm f

end CategoryTheory.Abelian.Ext

#print axioms CategoryTheory.Abelian.Ext.mapExactFunctor_comp
#print axioms CategoryTheory.Abelian.Ext.mapExactFunctor_mk₀
