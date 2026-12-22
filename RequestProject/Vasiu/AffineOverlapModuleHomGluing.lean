import RequestProject.Vasiu.OpenModuleHomRestriction
import RequestProject.Vasiu.AffineOpenHomExt
import RequestProject.Vasiu.ModuleLocalHomGluing

/-! Affine overlap top-section equality suffices to glue actual local module Homs,
provided the actual source Spec counit on that overlap is an isomorphism. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable {X : Scheme.{u}} (M N : X.Modules) {U V : X.Opens}
  (hUV : IsAffineOpen (U ⊓ V))
  [hIso : IsIso ((M.restrict hUV.fromSpec).fromTildeΓ)]
  (φ : M.restrict U.ι ⟶ N.restrict U.ι)
  (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
  (hcompat : ∀ s : Γ(M,U ⊓ V),
    openModuleHomApp M N U (U ⊓ V) φ inf_le_left s =
      openModuleHomApp M N V (U ⊓ V) ψ inf_le_right s)

include hUV hIso hcompat in
 theorem affineOverlap_openModuleHomApp_eq
    (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) (s : Γ(M,W)) :
    openModuleHomApp M N U W φ hWU s =
      openModuleHomApp M N V W ψ hWV s := by
  have hlocal : restrictOpenModuleHom M N (show U ⊓ V ≤ U from inf_le_left) φ =
      restrictOpenModuleHom M N (show U ⊓ V ≤ V from inf_le_right) ψ := by
    apply affineOpenHom_ext M N (U ⊓ V) hUV
    intro t
    rw [openModuleHomApp_restrict, openModuleHomApp_restrict]
    exact hcompat t
  have hh := congrArg (fun k =>
    openModuleHomApp M N (U ⊓ V) W k (le_inf hWU hWV) s) hlocal
  simpa only [openModuleHomApp_restrict] using! hh

def glueModuleHomsOfAffineOverlap (hcover : U ⊔ V = ⊤) : M ⟶ N :=
  glueRestrictedModuleHoms M N φ ψ hcover
    (affineOverlap_openModuleHomApp_eq M N hUV φ ψ hcompat)

theorem glueModuleHomsOfAffineOverlap_left (hcover : U ⊔ V = ⊤)
    (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op
      (Scheme.Modules.Hom.app
        (glueModuleHomsOfAffineOverlap M N hUV φ ψ hcompat hcover) W s) =
      openModuleHomApp M N U (W ⊓ U) φ inf_le_right
        (M.presheaf.map (homOfLE inf_le_left).op s) :=
  glueRestrictedModuleHoms_left M N φ ψ hcover _ W s

theorem glueModuleHomsOfAffineOverlap_right (hcover : U ⊔ V = ⊤)
    (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op
      (Scheme.Modules.Hom.app
        (glueModuleHomsOfAffineOverlap M N hUV φ ψ hcompat hcover) W s) =
      openModuleHomApp M N V (W ⊓ V) ψ inf_le_right
        (M.presheaf.map (homOfLE inf_le_left).op s) :=
  glueRestrictedModuleHoms_right M N φ ψ hcover _ W s
end VasiuICM
#print axioms VasiuICM.affineOverlap_openModuleHomApp_eq
#print axioms VasiuICM.glueModuleHomsOfAffineOverlap
