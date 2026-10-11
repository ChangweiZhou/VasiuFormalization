import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! # The constructed derived Ext groups of actual module sheaves

The standard derived category supplies these groups. No smallness or
cohomology-existence premise is added to the geometry.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

instance moduleSheafHasExt : HasExt.{u + 1} X.Modules := HasExt.standard X.Modules

/-- Cohomology represented by the actual unit object in the module derived category. -/
abbrev moduleDerivedSections (M : X.Modules) (n : ℕ) : Type (u + 1) :=
  Ext.{u + 1} (C := X.Modules) (SheafOfModules.unit X.ringCatSheaf : X.Modules) M n

end AlgebraicGeometry.Scheme.Modules
