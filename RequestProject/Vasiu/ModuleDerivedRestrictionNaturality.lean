import RequestProject.Vasiu.ModuleDerivedRestriction
import RequestProject.Vasiu.DerivedExtExactFunctorNaturality

/-! # Naturality and degree-zero computation of actual derived restriction -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- Derived restriction commutes with the actual morphism of coefficient sheaves. -/
theorem moduleDerivedRestriction_naturality {M N : Y.Modules} (f : M ⟶ N)
    (n : ℕ) (e : moduleDerivedSections M n) :
    moduleDerivedRestriction j N n (e.comp (Ext.mk₀ f) (add_zero n)) =
      (moduleDerivedRestriction j M n e).comp
        (Ext.mk₀ ((restrictFunctor j).map f)) (add_zero n) := by
  simp only [moduleDerivedRestriction_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

/-- Degree zero agrees with the original restricted morphism and unit comparison. -/
@[simp] theorem moduleDerivedRestriction_mk₀ (M : Y.Modules)
    (f : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ M) :
    moduleDerivedRestriction j M 0 (Ext.mk₀ f) =
      Ext.mk₀ ((restrictUnitIsoPullback j).inv ≫ (restrictFunctor j).map f) := by
  simp only [moduleDerivedRestriction_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.moduleDerivedRestriction_naturality
#print axioms AlgebraicGeometry.Scheme.Modules.moduleDerivedRestriction_mk₀
