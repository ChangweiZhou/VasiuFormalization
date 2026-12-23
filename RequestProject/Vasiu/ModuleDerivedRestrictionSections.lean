import RequestProject.Vasiu.ModuleDerivedRestrictionNaturality
import RequestProject.Vasiu.ModuleGlobalSectionHom

/-! # Derived degree-zero restriction is literal restriction of sections -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The canonical unit comparison sends the actual restricted unit section to one. -/
theorem restrictUnitIso_hom_app_top_one :
    Hom.app (restrictUnitIsoPullback j).hom ⊤ (1 : Γ(Y, j ''ᵁ ⊤)) = (1 : Γ(X, ⊤)) := by
  have h := pullbackUnitIso_hom_app_pullbackLocalSection_unitSection j ⊤
  rw [AnthropicModuleFramePullback.pullbackLocalSection_openImmersion] at h
  simp only [restrictAdjunction_unit_app_app] at h
  erw [map_unitSection (X := Y)] at h
  change Hom.app (restrictUnitIsoPullback j).hom (j ⁻¹ᵁ ⊤)
    (unitSection (j ''ᵁ (j ⁻¹ᵁ ⊤))) = unitSection (j ⁻¹ᵁ ⊤) at h
  simpa only [Scheme.Hom.preimage_top, unitSection_def] using! h

/-- The inverse unit comparison also retains the actual unit section. -/
theorem restrictUnitIso_inv_app_top_one :
    Hom.app (restrictUnitIsoPullback j).inv ⊤ (1 : Γ(X, ⊤)) = (1 : Γ(Y, j ''ᵁ ⊤)) := by
  have h := congrArg
    (fun (f : (restrictFunctor j).obj (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶
        (restrictFunctor j).obj (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) =>
      Hom.app (X := X) f ⊤ (1 : Γ(Y, j ''ᵁ ⊤)))
    (restrictUnitIsoPullback j).hom_inv_id
  change Hom.app (restrictUnitIsoPullback j).inv ⊤
    (Hom.app (restrictUnitIsoPullback j).hom ⊤ (1 : Γ(Y, j ''ᵁ ⊤))) = _ at h
  rw [restrictUnitIso_hom_app_top_one] at h
  exact h

/-- Restricting a unit morphism represents the literal restricted global section. -/
theorem globalSectionHomEquiv_restrict (M : Y.Modules) (s : Γ(M, ⊤)) :
    (restrictUnitIsoPullback j).inv ≫ (restrictFunctor j).map (globalSectionHomEquiv s) =
      globalSectionHomEquiv
        (M.presheaf.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op s) := by
  apply globalSectionHomEquiv.symm.injective
  change Hom.app (globalSectionHomEquiv s) (j ''ᵁ ⊤)
    (Hom.app (restrictUnitIsoPullback j).inv ⊤ (1 : Γ(X, ⊤))) = _
  rw [restrictUnitIso_inv_app_top_one, globalSectionHomEquiv_symm_apply,
    globalSectionHomEquiv_app_one]
  change (SheafOfModules.unitHomEquiv M
    ((SheafOfModules.unitHomEquiv M).symm (globalSectionFamily s))).val
      (.op (j ''ᵁ ⊤)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The actual derived map in degree zero is the original section restriction. -/
theorem moduleDerivedRestriction_globalSection (M : Y.Modules) (s : Γ(M, ⊤)) :
    moduleDerivedRestriction j M 0 (Ext.mk₀ (C := Y.Modules) (globalSectionHomEquiv (M := M) s)) =
      Ext.mk₀ (C := X.Modules) (globalSectionHomEquiv (M := M.restrict j)
        (M.presheaf.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op s)) := by
  rw [moduleDerivedRestriction_mk₀, globalSectionHomEquiv_restrict]

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.moduleDerivedRestriction_globalSection
