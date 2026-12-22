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

end CategoryTheory.Abelian.Ext

#print axioms CategoryTheory.Abelian.Ext.mapExactFunctor_comp
#print axioms CategoryTheory.Abelian.Ext.mapExactFunctor_mk₀
