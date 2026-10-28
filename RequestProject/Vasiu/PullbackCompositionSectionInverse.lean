-- Helper for canonical base-change pasting.
import RequestProject.Reuse.AnthropicModuleFramePullback

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

theorem pullbackComp_inv_app_pullbackLocalSection
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (s : Γ(M,U)) :
    Hom.app ((Scheme.Modules.pullbackComp f g).inv.app M)
        (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (pullbackLocalSection (f ≫ g) s) =
      pullbackLocalSection f (pullbackLocalSection g s) := by
  have h := AnthropicModuleFramePullback.pullbackComp_hom_app_app_pullbackLocalSection
    f g M U s
  have hh := congrArg
    (fun t => Hom.app ((Scheme.Modules.pullbackComp f g).inv.app M)
      (f ⁻¹ᵁ (g ⁻¹ᵁ U)) t) h
  exact hh.symm.trans (AnthropicModuleFramePullback.iso_inv_hom_app_apply
    ((Scheme.Modules.pullbackComp f g).app M) (f ⁻¹ᵁ (g ⁻¹ᵁ U)) _)

end VasiuICM

#print axioms VasiuICM.pullbackComp_inv_app_pullbackLocalSection
