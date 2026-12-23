import RequestProject.Vasiu.ModuleRestrictionExact
import RequestProject.Vasiu.ModuleSheafDerivedExt
import RequestProject.Reuse.AnthropicModuleFramePullback
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! # Actual derived restriction on module-sheaf cohomology

The map is induced by the exact literal restriction functor and the canonical
restriction isomorphism on the unit module. Its source and target are the
constructed derived Ext groups, with no supplied cohomology or exactness data.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The actual restricted unit identifies with the unit on the open subscheme. -/
def restrictUnitIsoPullback :
    (restrictFunctor j).obj (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  (restrictFunctorIsoPullback j).app _ ≪≫ pullbackUnitIso j

/-- Restriction of the actual derived global sections along an open immersion. -/
def moduleDerivedRestriction (M : Y.Modules) (n : ℕ) :
    moduleDerivedSections M n →+ moduleDerivedSections (M.restrict j) n :=
  ((Ext.mk₀ (restrictUnitIsoPullback j).inv).precomp (M.restrict j) (zero_add n)).comp
    ((restrictFunctor j).mapExtAddHom
      (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) M n)

@[simp] theorem moduleDerivedRestriction_apply (M : Y.Modules) (n : ℕ)
    (e : moduleDerivedSections M n) :
    moduleDerivedRestriction j M n e =
      (Ext.mk₀ (restrictUnitIsoPullback j).inv).comp
        (e.mapExactFunctor (restrictFunctor j)) (zero_add n) := rfl

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.moduleDerivedRestriction
