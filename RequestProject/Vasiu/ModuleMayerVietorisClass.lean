import RequestProject.Vasiu.MayerVietorisLocalLiftExistence
import RequestProject.Vasiu.ModuleExtToAbelianNaturality
import Mathlib.Topology.Sheaves.MayerVietoris

/-! Actual module SES connecting class equals the native first-minus-second
Mayer--Vietoris class. The overlap section is produced, not assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM

variable {X : Scheme.{u}}
local instance : HasExt.{u+1} X.Modules := Scheme.Modules.moduleSheafHasExt
local instance : HasExt.{u}
    (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  abelianSheaf_hasExt X.toTopCat
local instance : (SheafOfModules.toSheaf.{u} X.ringCatSheaf).PreservesZeroMorphisms :=
  moduleForget_preservesZeroMorphisms

lemma abelianConnectingClass_transport
    {S : ShortComplex (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) {U V : X.Opens} (h : U = V)
    (z : S.X₃.val.obj (op V)) :
    cast (congrArg (fun W => ↥(S.X₁.H' 1 W)) h)
      ((Ext.mk₀ ((freeAbelianOpenHomEquiv U S.X₃).symm
        (S.X₃.val.map (eqToHom h).op z))).comp hS.extClass (zero_add 1)) =
      (Ext.mk₀ ((freeAbelianOpenHomEquiv V S.X₃).symm z)).comp
        hS.extClass (zero_add 1) := by
  subst V
  simp

theorem moduleExtToAbelianH_exists_mayerVietoris_class
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (z : Γ(S.X₃, ⊤)) (a : Γ(S.X₂, U)) (b : Γ(S.X₂, V))
    (ha : Scheme.Modules.Hom.app S.g U a =
      S.X₃.presheaf.map (homOfLE le_top).op z)
    (hb : Scheme.Modules.Hom.app S.g V b =
      S.X₃.presheaf.map (homOfLE le_top).op z) :
    ∃ c : Γ(S.X₁, U ⊓ V),
      Scheme.Modules.Hom.app S.f (U ⊓ V) c =
        S.X₂.presheaf.map (homOfLE inf_le_left).op a -
          S.X₂.presheaf.map (homOfLE inf_le_right).op b ∧
      moduleExtToAbelianH X S.X₁ 1
        (Scheme.Modules.sectionConnectingObstruction hS z) =
      cast (congrArg (fun W =>
        ↥(((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj S.X₁).H' 1 W)) hcover)
        ((_root_.Opens.mayerVietorisSquare U V).δ
          ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj S.X₁) 0 1 (by omega)
          (Ext.mk₀ ((freeAbelianOpenHomEquiv (U ⊓ V)
            ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).obj S.X₁)).symm c))) := by
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let T : ShortComplex
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    @ShortComplex.map X.Modules
      (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) _ _ _ _ S
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
      (moduleForget_preservesZeroMorphisms (X := X))
  let M := _root_.Opens.mayerVietorisSquare U V
  let zUV : T.X₃.val.obj (op (U ⊔ V)) :=
    T.X₃.val.map (eqToHom hcover).op z
  have ha' : T.g.hom.app (op M.X₂) a = T.X₃.val.map M.f₂₄.op zUV := by
    change Scheme.Modules.Hom.app S.g U a =
      (T.X₃.val.map (eqToHom hcover).op ≫
        T.X₃.val.map (homOfLE le_sup_left).op) z
    rw [← Functor.map_comp]
    exact ha
  have hb' : T.g.hom.app (op M.X₃) b = T.X₃.val.map M.f₃₄.op zUV := by
    change Scheme.Modules.Hom.app S.g V b =
      (T.X₃.val.map (eqToHom hcover).op ≫
        T.X₃.val.map (homOfLE le_sup_right).op) z
    rw [← Functor.map_comp]
    exact hb
  obtain ⟨c, hc, hclass⟩ := mayerVietoris_exists_localLift_class
    M (moduleAbelianShortExact hS) zUV a b ha' hb'
  refine ⟨c, hc, ?_⟩
  rw [moduleExtToAbelianH_sectionConnecting]
  have ht := abelianConnectingClass_transport (moduleAbelianShortExact hS) hcover z
  exact ht.symm.trans (congrArg
    (cast (congrArg (fun W => ↥(T.X₁.H' 1 W)) hcover)) hclass.symm)

end VasiuICM


#print axioms VasiuICM.moduleExtToAbelianH_exists_mayerVietoris_class
