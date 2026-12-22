import RequestProject.Vasiu.ModuleExtToAbelianH
import RequestProject.Vasiu.ExactFunctorExtNaturality
import RequestProject.Vasiu.ModuleSectionConnectingMap

/-! Exact original connecting-class naturality for exact forgetting.
The right side uses the native mapped SES and native Ext.extClass;
no equality of kernels or unspecified sign is substituted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM
variable {X : Scheme.{u}}

local instance : HasExt.{u+1} X.Modules := Scheme.Modules.moduleSheafHasExt
local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat
local instance : (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive :=
  moduleForget_additive X
local instance : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) :=
  moduleForget_preservesFiniteColimits X
theorem moduleForget_preservesZeroMorphisms :
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf).PreservesZeroMorphisms := by
  letI := moduleForget_additive X
  infer_instance

/-- Actual mapped short exact sequence, with the functor universe pinned. -/
lemma moduleAbelianShortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (@ShortComplex.map X.Modules
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _ _ _ S
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
      (moduleForget_preservesZeroMorphisms (X := X))).ShortExact :=
  @ShortComplex.ShortExact.map_of_exact X.Modules
    (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _ _ _ S hS
    (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (moduleForget_preservesZeroMorphisms (X := X))
    (moduleForget_preservesFiniteLimits X) (moduleForget_preservesFiniteColimits X)

lemma freeAbelianTopToModuleUnit_comp {M : X.Modules} (z : Γ(M,⊤)) :
    freeAbelianTopToModuleUnit X ≫
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf).map
        (Scheme.Modules.globalSectionHomEquiv z) =
      (freeAbelianOpenHomEquiv (⊤ : X.Opens)
        ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj M)).symm z := by
  apply (freeAbelianOpenHomEquiv (⊤ : X.Opens)
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj M)).injective
  rw [Equiv.apply_symm_apply,freeAbelianOpenHomEquiv_apply]
  have hunit : (freeAbelianTopToModuleUnit X).hom.app (op (⊤ : X.Opens))
      (gen (J := _root_.Opens.grothendieckTopology X) (⊤ : X.Opens)) =
        (1 : Γ(X,⊤)) := by
    exact (freeAbelianOpenHomEquiv (⊤ : X.Opens)
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj
        (SheafOfModules.unit X.ringCatSheaf : X.Modules))).apply_symm_apply _
  change Scheme.Modules.Hom.app (Scheme.Modules.globalSectionHomEquiv z) ⊤
    ((freeAbelianTopToModuleUnit X).hom.app (op (⊤ : X.Opens)) (gen ⊤)) = z
  rw [hunit,Scheme.Modules.globalSectionHomEquiv_app_one]

/-- Equality of the original connecting class and the native abelian class. -/
theorem moduleExtToAbelianH_sectionConnecting {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (z : Γ(S.X₃,⊤)) :
    moduleExtToAbelianH X S.X₁ 1
      (Scheme.Modules.sectionConnectingObstruction hS z) =
      (Ext.mk₀ ((freeAbelianOpenHomEquiv (⊤ : X.Opens)
        ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj S.X₃)).symm z)).comp
        (moduleAbelianShortExact hS).extClass (zero_add 1) := by
  rw [moduleExtToAbelianH_apply,Scheme.Modules.sectionConnectingObstruction_apply,
    exactFunctor_mapExt_comp,exactFunctor_mapExt_mk₀,exactFunctor_mapExt_extClass]
  rw [← Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,
    freeAbelianTopToModuleUnit_comp]

end VasiuICM

#print axioms VasiuICM.moduleExtToAbelianH_sectionConnecting
#print axioms VasiuICM.moduleAbelianShortExact
