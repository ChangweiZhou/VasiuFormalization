import RequestProject.Reuse.AnthropicModuleFramePullback

/-! Exact ring-section readback of the native structure-module pullback iso. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

theorem pullbackUnitIso_hom_app_pullbackLocalSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y,U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
      (pullbackLocalSection f
        (show Γ(SheafOfModules.unit Y.ringCatSheaf,U) from s)) = f.app U s := by
  have hs : (show Γ(SheafOfModules.unit Y.ringCatSheaf,U) from s) =
      s • unitSection U := (smul_unitSection s).symm
  rw [hs,pullbackLocalSection_smul,Hom.app_smul,
    pullbackUnitIso_hom_app_pullbackLocalSection_unitSection]
  simp only [smul_unitSection]

end VasiuICM
#print axioms VasiuICM.pullbackUnitIso_hom_app_pullbackLocalSection
