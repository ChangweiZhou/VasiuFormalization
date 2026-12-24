import RequestProject.Vasiu.ModuleAffineSectionsLift
import RequestProject.Vasiu.ModuleSectionConnectingObstruction

/-! Source-only: detection for an actual ORIGINAL connecting class only.
No injectivity of the entire Ext-forget map or vanishing of all H¹ is assumed. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace VasiuICM

/-- Targeted native Ext exactness on an arbitrary abelian-sheaf SES. -/
theorem abelianSection_lift_of_boundary_eq_zero
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
    {T : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hT : T.ShortExact)
    (U : C) (x : T.X₃.H' 0 U)
    (hx : x.comp hT.extClass (zero_add 1) = 0) :
    ∃ w : T.X₂.obj.obj (op U), T.g.hom.app (op U) w =
      ArithCoh.SheafCoh.H0AddEquiv T.X₃ U x := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hT x (zero_add 1) hx
  refine ⟨ArithCoh.SheafCoh.H0AddEquiv T.X₂ U y, ?_⟩
  rw [← ArithCoh.SheafCoh.H0AddEquiv_comp_mk₀, hy]

variable {X : Scheme.{u}}

local instance : HasExt.{u + 1} X.Modules := Scheme.Modules.moduleSheafHasExt
local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat

/-- Vanishing of the image of THIS original boundary produces an actual
section lift through the original module-sheaf projection. -/
theorem moduleSection_lift_of_connectingImage_eq_zero
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (z : Γ(S.X₃, ⊤))
    (hz : moduleExtToAbelianH X S.X₁ 1
      (Scheme.Modules.sectionConnectingObstruction hS z) = 0) :
    ∃ w : Γ(S.X₂, ⊤), Scheme.Modules.Hom.app S.g ⊤ w = z := by
  let T : ShortComplex
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    @ShortComplex.map X.Modules
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _ _ _ S
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
      (moduleForget_preservesZeroMorphisms (X := X))
  let x : T.X₃.H' 0 (⊤ : X.Opens) :=
    Ext.mk₀ ((freeAbelianOpenHomEquiv (⊤ : X.Opens) T.X₃).symm z)
  have hT : T.ShortExact := moduleAbelianShortExact hS
  have hx : x.comp hT.extClass (zero_add 1) = 0 := by
    rw [moduleExtToAbelianH_sectionConnecting hS z] at hz
    exact hz
  obtain ⟨w, hw⟩ := abelianSection_lift_of_boundary_eq_zero hT (⊤ : X.Opens) x hx
  refine ⟨w, hw.trans ?_⟩
  change ArithCoh.SheafCoh.H0AddEquiv T.X₃ (⊤ : X.Opens)
    (Ext.mk₀ ((freeAbelianOpenHomEquiv (⊤ : X.Opens) T.X₃).symm z)) = z
  rw [ArithCoh.SheafCoh.H0AddEquiv_mk₀]
  exact (freeAbelianOpenHomEquiv_apply (⊤ : X.Opens) T.X₃ _).symm.trans
    ((freeAbelianOpenHomEquiv (⊤ : X.Opens) T.X₃).apply_symm_apply z)

/-- Targeted reflection of zero on the ORIGINAL boundary, deduced from the
actual lift and native module connecting exactness, not an Ext-injectivity premise. -/
theorem moduleConnecting_eq_zero_of_image_eq_zero
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (z : Γ(S.X₃, ⊤))
    (hz : moduleExtToAbelianH X S.X₁ 1
      (Scheme.Modules.sectionConnectingObstruction hS z) = 0) :
    Scheme.Modules.sectionConnectingObstruction hS z = 0 :=
  (Scheme.Modules.sectionConnectingObstruction_eq_zero_iff hS z).mpr
    (moduleSection_lift_of_connectingImage_eq_zero hS z hz)

end VasiuICM

#print axioms VasiuICM.moduleSection_lift_of_connectingImage_eq_zero
#print axioms VasiuICM.moduleConnecting_eq_zero_of_image_eq_zero

#print axioms VasiuICM.abelianSection_lift_of_boundary_eq_zero
