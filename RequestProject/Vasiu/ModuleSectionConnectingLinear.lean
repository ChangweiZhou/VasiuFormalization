import RequestProject.Vasiu.ModuleGlobalLinear
import RequestProject.Vasiu.ModuleSectionConnectingObstruction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! # The actual derived connecting obstruction is coefficient-linear -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

local instance : Module Γ(X, ⊤)
    ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ S.X₃) :=
  (globalSectionLinear (X := X)).homModule _ _

/-- The actual Ext connecting map is linear over original global functions. -/
def sectionConnectingLinear (hS : S.ShortExact) :
    Γ(S.X₃, ⊤) →ₗ[Γ(X, ⊤)]
      Ext.{u + 1} (C := X.Modules)
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) S.X₁ 1 where
  toAddHom := sectionConnectingObstruction hS
  map_smul' r z := by
    change (Ext.mk₀ (C := X.Modules) (globalSectionHomLinearEquiv (r • z))).comp
        hS.extClass (zero_add 1) =
      r • (Ext.mk₀ (C := X.Modules) (globalSectionHomLinearEquiv z)).comp
        hS.extClass (zero_add 1)
    rw [_root_.map_smul, Ext.mk₀_smul, Ext.smul_comp]

/-- Linearity keeps the original exact global-lift criterion. -/
theorem sectionConnectingLinear_eq_zero_iff (hS : S.ShortExact) (z : Γ(S.X₃, ⊤)) :
    sectionConnectingLinear hS z = 0 ↔
      ∃ w : Γ(S.X₂, ⊤), Scheme.Modules.Hom.app S.g ⊤ w = z :=
  sectionConnectingObstruction_eq_zero_iff hS z

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.sectionConnectingLinear
#print axioms AlgebraicGeometry.Scheme.Modules.sectionConnectingLinear_eq_zero_iff
