-- Literal section readback of the canonical
-- adjunction-mate base-change morphism. No invertibility assumptions.
import RequestProject.Vasiu.CanonicalPushforwardBaseChange
import RequestProject.Reuse.AnthropicModulesPullbackLocalSection

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S Y T : Scheme.{u}}
  (p : X ⟶ S) (q : Y ⟶ T) (f : Y ⟶ X) (g : T ⟶ S)
  (h : f ≫ p = q ≫ g)

def baseChangeSectionPreimageEq (U : S.Opens) :
    f ⁻¹ᵁ (p ⁻¹ᵁ U) = q ⁻¹ᵁ (g ⁻¹ᵁ U) := by
  change (f ≫ p) ⁻¹ᵁ U = (q ≫ g) ⁻¹ᵁ U
  exact congrArg (fun k : Y ⟶ S => k ⁻¹ᵁ U) h

/-- Pulling a genuine original direct-image section through the base-change
map is its actual f-pullback, with the square's open transport displayed. -/
theorem pushforwardBaseChangeHom_pullbackLocalSection
    (M : X.Modules) (U : S.Opens)
    (s : Γ((Scheme.Modules.pushforward p).obj M,U)) :
    Hom.app (pushforwardBaseChangeHom p q f g h M) (g ⁻¹ᵁ U)
        (pullbackLocalSection g s) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map
        (eqToHom (baseChangeSectionPreimageEq p q f g h U).symm).op
        (pullbackLocalSection f (s : Γ(M,p ⁻¹ᵁ U))) := by
  have hh := congrArg (fun k => Hom.app k U s)
    (pushforwardBaseChangeHom_unit p q f g h M)
  simp only [pushforwardBaseChangeAdjoint,Hom.comp_app,CategoryTheory.comp_apply,
    Scheme.Modules.pushforward_map_app,Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app,Scheme.Modules.pushforwardCongr_hom_app_app,
    Hom.id_app,CategoryTheory.id_apply] at hh
  simpa only [pullbackLocalSection_def] using! hh

/-- Pure scalar multiples have the literal local tensor comparison formula. -/
theorem pushforwardBaseChangeHom_smul_pullbackLocalSection
    (M : X.Modules) (U : S.Opens) (d : Γ(T,g ⁻¹ᵁ U))
    (s : Γ((Scheme.Modules.pushforward p).obj M,U)) :
    Hom.app (pushforwardBaseChangeHom p q f g h M) (g ⁻¹ᵁ U)
        (d • pullbackLocalSection g s) =
      (q.app (g ⁻¹ᵁ U)).hom d •
        ((Scheme.Modules.pullback f).obj M).presheaf.map
          (eqToHom (baseChangeSectionPreimageEq p q f g h U).symm).op
          (pullbackLocalSection f (s : Γ(M,p ⁻¹ᵁ U))) := by
  rw [Hom.app_smul,pushforwardBaseChangeHom_pullbackLocalSection]
  rfl

/-- At top, the native comparison is precisely the global pure-section map. -/
theorem pushforwardBaseChangeHom_top
    (M : X.Modules) (d : Γ(T,⊤))
    (s : Γ((Scheme.Modules.pushforward p).obj M,⊤)) :
    Hom.app (pushforwardBaseChangeHom p q f g h M) ⊤
        (d • (show Γ((Scheme.Modules.pullback g).obj
          ((Scheme.Modules.pushforward p).obj M),⊤) from
            pullbackLocalSection g (L := (Scheme.Modules.pushforward p).obj M)
              (U := ⊤) s)) =
      q.appTop.hom d • (show Γ((Scheme.Modules.pullback f).obj M,⊤) from
        pullbackLocalSection f (L := M) (U := ⊤) (s : Γ(M,⊤))) := by
  have hh := pushforwardBaseChangeHom_smul_pullbackLocalSection p q f g h M ⊤ d s
  simp only [Scheme.Hom.preimage_top,eqToHom_refl,CategoryTheory.op_id] at hh
  rw [((Scheme.Modules.pullback f).obj M).presheaf.map_id] at hh
  exact hh

end VasiuICM

#print axioms VasiuICM.pushforwardBaseChangeHom_top
