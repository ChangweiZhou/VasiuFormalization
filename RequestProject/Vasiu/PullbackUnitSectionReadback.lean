import RequestProject.Reuse.AnthropicModuleFramePullback

/-! Literal structure-ring readback of the actual
pullback unit isomorphism on EVERY section, not only the unit section. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace AlgebraicGeometry.Scheme.Modules

theorem pullbackUnitIso_hom_app_pullbackLocalSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (a : Γ(Y,U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
      (pullbackLocalSection f
        (a : Γ((SheafOfModules.unit Y.ringCatSheaf : Y.Modules),U))) =
      f.app U a := by
  have ha : a • unitSection U =
      (a : Γ((SheafOfModules.unit Y.ringCatSheaf : Y.Modules),U)) := by
    change a * 1 = a
    exact mul_one a
  conv_lhs => rw [← ha]
  rw [pullbackLocalSection_smul,Hom.app_smul,
    pullbackUnitIso_hom_app_pullbackLocalSection_unitSection]
  change f.app U a * 1 = f.app U a
  exact mul_one _

end AlgebraicGeometry.Scheme.Modules
#print axioms AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_hom_app_pullbackLocalSection
