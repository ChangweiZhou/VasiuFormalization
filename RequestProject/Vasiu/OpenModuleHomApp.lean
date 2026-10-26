import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict

/-! Literal original-section application of a morphism restricted to an open.
Only the native restriction adjunction is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

variable {X : Scheme.{u}} (M N : X.Modules) (U W : X.Opens)

theorem restrictionUnit_app_isIso (hW : W ≤ U) :
    IsIso (((Scheme.Modules.restrictAdjunction U.ι).unit.app N).val.app (op W)) := by
  let e : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] using inf_eq_right.mpr hW
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (N.presheaf.map
    (homOfLE (U.ι.image_preimage_le W)).op)
  have he : homOfLE (U.ι.image_preimage_le W) = eqToHom e := Subsingleton.elim _ _
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

def openModuleHomApp
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (hW : W ≤ U) :
    Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W) := by
  letI := restrictionUnit_app_isIso N U W hW
  exact ((((Scheme.Modules.restrictAdjunction U.ι).unit.app M ≫
    (Scheme.Modules.pushforward U.ι).map φ).val.app (op W)) ≫
      inv (((Scheme.Modules.restrictAdjunction U.ι).unit.app N).val.app (op W))).hom

theorem openModuleHomApp_unit
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (hW : W ≤ U) (s : Γ(M,W)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.restrictAdjunction U.ι).unit.app N) W
      (openModuleHomApp M N U W φ hW s) =
    Scheme.Modules.Hom.app ((Scheme.Modules.restrictAdjunction U.ι).unit.app M ≫
      (Scheme.Modules.pushforward U.ι).map φ) W s := by
  letI := restrictionUnit_app_isIso N U W hW
  let ηN := ((Scheme.Modules.restrictAdjunction U.ι).unit.app N).val.app (op W)
  let σ := ((Scheme.Modules.restrictAdjunction U.ι).unit.app M ≫
    (Scheme.Modules.pushforward U.ι).map φ).val.app (op W)
  have h : (σ ≫ inv ηN) ≫ ηN = σ := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  change ηN.hom ((σ ≫ inv ηN).hom s) = σ.hom s
  exact ConcreteCategory.congr_hom h s

 theorem openModuleHomApp_naturality
    (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    {V W : X.Opens} (hVW : V ≤ W) (hWU : W ≤ U) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE hVW).op (openModuleHomApp M N U W φ hWU s) =
      openModuleHomApp M N U V φ (hVW.trans hWU)
        (M.presheaf.map (homOfLE hVW).op s) := by
  let ηN := (Scheme.Modules.restrictAdjunction U.ι).unit.app N
  let σ := (Scheme.Modules.restrictAdjunction U.ι).unit.app M ≫
    (Scheme.Modules.pushforward U.ι).map φ
  letI := restrictionUnit_app_isIso N U V (hVW.trans hWU)
  apply (ConcreteCategory.bijective_of_isIso (ηN.val.app (op V))).1
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf ηN).naturality (homOfLE hVW).op)
      (openModuleHomApp M N U W φ hWU s)
  have hs := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf σ).naturality (homOfLE hVW).op) s
  let P := (Scheme.Modules.pushforward U.ι).obj (N.restrict U.ι)
  change Scheme.Modules.Hom.app ηN V
      (N.presheaf.map (homOfLE hVW).op (openModuleHomApp M N U W φ hWU s)) =
    Scheme.Modules.Hom.app ηN V
      (openModuleHomApp M N U V φ (hVW.trans hWU)
        (M.presheaf.map (homOfLE hVW).op s))
  change Scheme.Modules.Hom.app ηN V
      (N.presheaf.map (homOfLE hVW).op (openModuleHomApp M N U W φ hWU s)) =
    P.presheaf.map (homOfLE hVW).op
      (Scheme.Modules.Hom.app ηN W (openModuleHomApp M N U W φ hWU s)) at hn
  change Scheme.Modules.Hom.app σ V (M.presheaf.map (homOfLE hVW).op s) =
    P.presheaf.map (homOfLE hVW).op (Scheme.Modules.Hom.app σ W s) at hs
  have hW := openModuleHomApp_unit M N U W φ hWU s
  have hV := openModuleHomApp_unit M N U V φ (hVW.trans hWU)
    (M.presheaf.map (homOfLE hVW).op s)
  exact hn.trans ((congrArg (P.presheaf.map (homOfLE hVW).op) hW).trans
    (hs.symm.trans hV.symm))

end VasiuICM
#print axioms VasiuICM.openModuleHomApp
#print axioms VasiuICM.openModuleHomApp_naturality
