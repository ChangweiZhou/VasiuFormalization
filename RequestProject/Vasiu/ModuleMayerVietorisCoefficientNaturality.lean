import RequestProject.Vasiu.ModuleExtToAbelianNaturality
import RequestProject.Vasiu.FreeAbelianOpenNaturality
import RequestProject.Vasiu.MayerVietorisSectionExact

/-! Literal coefficient naturality for the exact-forget map and native MV class. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM
variable {X : Scheme.{u}}
local instance : HasExt.{u+1} X.Modules := Scheme.Modules.moduleSheafHasExt
local instance : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat
local instance : (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive := moduleForget_additive X
local instance : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) :=
  moduleForget_preservesFiniteColimits X

theorem moduleExtToAbelianH_postcomp {M N : X.Modules} (φ : M ⟶ N)
    (n : ℕ) (α : Scheme.Modules.moduleDerivedSections M n) :
    moduleExtToAbelianH X N n (α.comp (Ext.mk₀ φ) (add_zero n)) =
      (moduleExtToAbelianH X M n α).comp
        (Ext.mk₀ ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ)) (add_zero n) := by
  rw [moduleExtToAbelianH_apply,moduleExtToAbelianH_apply,
    exactFunctor_mapExt_comp,exactFunctor_mapExt_mk₀,Ext.comp_assoc_of_third_deg_zero]

variable {F G : Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}}

theorem H1_cast_postcomp (φ : F ⟶ G) {U V : X.Opens} (h : U = V) (z : F.H' 1 U) :
    (cast (congrArg (fun W => ↥(F.H' 1 W)) h) z).comp (Ext.mk₀ φ) (add_zero 1) =
      cast (congrArg (fun W => ↥(G.H' 1 W)) h) (z.comp (Ext.mk₀ φ) (add_zero 1)) := by
  subst V
  rfl

theorem mayerVietorisSectionClass_postcomp
    (S : (_root_.Opens.grothendieckTopology X).MayerVietorisSquare)
    (φ : F ⟶ G) (c : F.val.obj (op S.X₁)) :
    (mayerVietorisSectionClass S F c).comp (Ext.mk₀ φ) (add_zero 1) =
      mayerVietorisSectionClass S G (φ.val.app (op S.X₁) c) := by
  rw [mayerVietorisSectionClass_eq_mk₀,mayerVietorisSectionClass_eq_mk₀]
  have hc : (freeAbelianOpenHomEquiv S.X₁ F).symm c ≫ φ =
      (freeAbelianOpenHomEquiv S.X₁ G).symm (φ.val.app (op S.X₁) c) := by
    apply (freeAbelianOpenHomEquiv S.X₁ G).injective
    rw [freeAbelianOpenHomEquiv_postcomp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change (S.shortComplex_shortExact.extClass.comp
      (Ext.mk₀ ((freeAbelianOpenHomEquiv S.X₁ F).symm c)) (by omega)).comp
        (Ext.mk₀ φ) (add_zero 1) =
    S.shortComplex_shortExact.extClass.comp
      (Ext.mk₀ ((freeAbelianOpenHomEquiv S.X₁ G).symm (φ.val.app (op S.X₁) c))) (by omega)
  rw [Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀,hc]
end VasiuICM
#print axioms VasiuICM.moduleExtToAbelianH_postcomp
#print axioms VasiuICM.mayerVietorisSectionClass_postcomp
