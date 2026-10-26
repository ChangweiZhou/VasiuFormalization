import RequestProject.Vasiu.ModuleForgetExact
import RequestProject.Vasiu.AbelianSheafExt
import RequestProject.Vasiu.FreeAbelianOpenSections
import RequestProject.Vasiu.ModuleSheafDerivedExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Actual module Ext maps to native abelian sheaf cohomology by exact
forgetting and precomposition with the free-open morphism representing 1.
This is not an inverse equivalence and assumes no pushforward exactness.
Rebuilt from ea7784c and pinned native APIs. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM

variable (X : Scheme.{u})

local instance : HasExt.{u+1} X.Modules := Scheme.Modules.moduleSheafHasExt
local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat
local instance : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) :=
  moduleForget_preservesFiniteColimits X

theorem moduleForget_additive : (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem moduleForget_preservesFiniteLimits :
    PreservesFiniteLimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := inferInstance

/-- The native section-representing map for the unit section of the original ring. -/
def freeAbelianTopToModuleUnit :
    freeAbelianOpen (_root_.Opens.grothendieckTopology X) (⊤ : X.Opens) ⟶
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  (freeAbelianOpenHomEquiv ⊤ _).symm (1 : Γ(X,⊤))

/-- Exact forgetting with both Ext universes fixed BEFORE precomposition. -/
def moduleForgetExt (M : X.Modules) (n : ℕ) :
    Scheme.Modules.moduleDerivedSections M n →+
      Ext.{u}
        ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj
          (SheafOfModules.unit X.ringCatSheaf : X.Modules))
        ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj M) n :=
  @Functor.mapExtAddHom X.Modules _ _
    (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (moduleForget_additive X) (moduleForget_preservesFiniteLimits X)
    (moduleForget_preservesFiniteColimits X)
    (Scheme.Modules.moduleSheafHasExt (X := X)) (abelianSheaf_hasExt X.toTopCat)
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) M n

/-- The actual Ext-to-abelian-cohomology map, with the original unit source. -/
def moduleExtToAbelianH (M : X.Modules) (n : ℕ) :
    Scheme.Modules.moduleDerivedSections M n →+
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj M).H' n (⊤ : X.Opens) :=
  ((Ext.mk₀ (freeAbelianTopToModuleUnit X)).precomp _ (zero_add n)).comp
    (moduleForgetExt X M n)

@[simp] theorem moduleExtToAbelianH_apply (M : X.Modules) (n : ℕ)
    (α : Scheme.Modules.moduleDerivedSections M n) :
    moduleExtToAbelianH X M n α =
      (Ext.mk₀ (freeAbelianTopToModuleUnit X)).comp
        (@Ext.mapExactFunctor X.Modules _ _
          (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _
          (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (moduleForget_additive X) (moduleForget_preservesFiniteLimits X)
    (moduleForget_preservesFiniteColimits X)
          (Scheme.Modules.moduleSheafHasExt (X := X)) (abelianSheaf_hasExt X.toTopCat)
          (SheafOfModules.unit X.ringCatSheaf : X.Modules) M n α) (zero_add n) := rfl

end VasiuICM

#print axioms VasiuICM.moduleExtToAbelianH
#print axioms VasiuICM.moduleExtToAbelianH_apply
