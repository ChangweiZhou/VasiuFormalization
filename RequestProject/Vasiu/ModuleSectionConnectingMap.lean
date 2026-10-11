import RequestProject.Vasiu.ModuleGlobalSectionHom
import RequestProject.Vasiu.ModuleSheafDerivedExt

/-! # The actual additive Ext connecting map on original sections -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- The actual derived connecting map on top-open sections. -/
def sectionConnectingObstruction (hS : S.ShortExact) :
    Γ(S.X₃, ⊤) →+ Ext.{u + 1} (C := X.Modules)
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) S.X₁ 1 :=
  (hS.extClass.postcomp (SheafOfModules.unit X.ringCatSheaf : X.Modules) (zero_add 1)).comp
    (((Ext.addEquiv₀ (C := X.Modules)).symm :
        ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ S.X₃) ≃+
          Ext.{u + 1} (C := X.Modules) (SheafOfModules.unit X.ringCatSheaf : X.Modules) S.X₃ 0).toAddMonoidHom.comp
      globalSectionHomAddEquiv.toAddMonoidHom)

@[simp] theorem sectionConnectingObstruction_apply (hS : S.ShortExact) (z : Γ(S.X₃, ⊤)) :
    sectionConnectingObstruction hS z =
      (Ext.mk₀ (C := X.Modules) (globalSectionHomEquiv z)).comp hS.extClass (zero_add 1) := rfl

end AlgebraicGeometry.Scheme.Modules
