import RequestProject.Vasiu.OpenModuleHomApp
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Gluing actual module morphisms from local section maps.
The Bool-cover section-gluing proof adapts the native-sheaf pattern in
VasiuFormalization@18d5a0476603a8bdfd60b23e7c200d1ed0bc1bad,
RequestProject/Vasiu/ModulePairPowerGluing.lean, blob
403a3952629fe4bd022461fc19dfe451ea0b1131. No power/frame assumption is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM
namespace ModuleLocalGlue
variable {X : Scheme.{u}} (M N : X.Modules)

lemma res_comp {A B C : X.Opens} (hAB : A ≤ B) (hBC : B ≤ C) (s : Γ(M,C)) :
    M.presheaf.map (homOfLE hAB).op (M.presheaf.map (homOfLE hBC).op s) =
      M.presheaf.map (homOfLE (hAB.trans hBC)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

structure LocalMap (U : X.Opens) where
  app (W : X.Opens) (hW : W ≤ U) : Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W)
  naturality {A B : X.Opens} (hAB : A ≤ B) (hBU : B ≤ U) (s : Γ(M,B)) :
    N.presheaf.map (homOfLE hAB).op (app B hBU s) =
      app A (hAB.trans hBU) (M.presheaf.map (homOfLE hAB).op s)

def localMapOfRestrictedHom {U : X.Opens}
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) : LocalMap M N U where
  app W hW := openModuleHomApp M N U W φ hW
  naturality hAB hBU s := openModuleHomApp_naturality M N U φ hAB hBU s

lemma pair_glue {T A B : X.Opens} (hAT : A ≤ T) (hBT : B ≤ T)
    (hc : T ≤ A ⊔ B) (a : Γ(N,A)) (b : Γ(N,B))
    (hab : N.presheaf.map (homOfLE inf_le_left).op a =
      N.presheaf.map (homOfLE inf_le_right).op b) :
    ∃ z : Γ(N,T), N.presheaf.map (homOfLE hAT).op z = a ∧
      N.presheaf.map (homOfLE hBT).op z = b := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  let cover : Bool → X.Opens := fun i => if i then B else A
  have hle (i : Bool) : cover i ≤ T := by cases i <;> assumption
  have hcov : T ≤ ⨆ i, cover i := by
    intro x hx
    rcases hc hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false,hx⟩
    · exact Opens.mem_iSup.mpr ⟨true,hx⟩
  let t (i : Bool) : Γ(N,cover i) := by cases i; exact a; exact b
  have ht : TopCat.Presheaf.IsCompatible F.1 cover t := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact hab
    · have h := congrArg (N.presheaf.map
        (homOfLE (show B ⊓ A ≤ A ⊓ B from le_inf inf_le_right inf_le_left)).op) hab
      simpa only [res_comp] using! h.symm
    · rfl
  obtain ⟨z,hz,_⟩ := F.existsUnique_gluing' cover T (fun i => homOfLE (hle i)) hcov t ht
  exact ⟨z,hz false,hz true⟩

variable {M N} {U V : X.Opens} (f : LocalMap M N U) (g : LocalMap M N V)
  (hcover : U ⊔ V = ⊤)
  (hfg : ∀ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) (s : Γ(M,W)),
    f.app W hWU s = g.app W hWV s)

include hcover in
lemma cover_inter (W : X.Opens) : W ≤ (W ⊓ U) ⊔ (W ⊓ V) := by
  rw [← inf_sup_left, hcover, inf_top_eq]

include hcover hfg in
lemma exists_glueSection (W : X.Opens) (s : Γ(M,W)) :
    ∃ z : Γ(N,W),
      N.presheaf.map (homOfLE inf_le_left).op z =
        f.app (W ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) ∧
      N.presheaf.map (homOfLE inf_le_left).op z =
        g.app (W ⊓ V) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) := by
  apply pair_glue N inf_le_left inf_le_left (cover_inter hcover W)
  rw [f.naturality, g.naturality]
  simp only [res_comp]
  exact hfg _ (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) _

def glueSection (W : X.Opens) (s : Γ(M,W)) : Γ(N,W) :=
  Classical.choose (exists_glueSection f g hcover hfg W s)

lemma glueSection_left (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op (glueSection f g hcover hfg W s) =
      f.app (W ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) :=
  (Classical.choose_spec (exists_glueSection f g hcover hfg W s)).1
lemma glueSection_right (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op (glueSection f g hcover hfg W s) =
      g.app (W ⊓ V) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) :=
  (Classical.choose_spec (exists_glueSection f g hcover hfg W s)).2

include hcover in
lemma section_ext (W : X.Opens) (s t : Γ(N,W))
    (hU : N.presheaf.map (homOfLE (show W ⊓ U ≤ W from inf_le_left)).op s =
      N.presheaf.map (homOfLE inf_le_left).op t)
    (hV : N.presheaf.map (homOfLE (show W ⊓ V ≤ W from inf_le_left)).op s =
      N.presheaf.map (homOfLE inf_le_left).op t) : s = t := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  exact F.eq_of_locally_eq₂ (homOfLE inf_le_left) (homOfLE inf_le_left)
    (cover_inter hcover W) s t hU hV

def glueLinear (W : X.Opens) : Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W) where
  toFun := glueSection f g hcover hfg W
  map_add' a b := by
    apply section_ext hcover W
    · simp only [glueSection_left, map_add]
    · simp only [glueSection_right, map_add]
  map_smul' r s := by
    apply section_ext hcover W
    · simp only [glueSection_left, N.map_smul, M.map_smul, map_smul, RingHom.id_apply]
    · simp only [glueSection_right, N.map_smul, M.map_smul, map_smul, RingHom.id_apply]

lemma glueSection_naturality {A B : X.Opens} (hAB : A ≤ B) (s : Γ(M,B)) :
    N.presheaf.map (homOfLE hAB).op (glueSection f g hcover hfg B s) =
      glueSection f g hcover hfg A (M.presheaf.map (homOfLE hAB).op s) := by
  apply section_ext hcover A
  · have hn := congrArg (N.presheaf.map
      (homOfLE (show A ⊓ U ≤ B ⊓ U from inf_le_inf_right U hAB)).op)
      (glueSection_left f g hcover hfg B s)
    rw [f.naturality] at hn
    simp only [res_comp] at hn
    simpa only [glueSection_left, res_comp] using! hn
  · have hn := congrArg (N.presheaf.map
      (homOfLE (show A ⊓ V ≤ B ⊓ V from inf_le_inf_right V hAB)).op)
      (glueSection_right f g hcover hfg B s)
    rw [g.naturality] at hn
    simp only [res_comp] at hn
    simpa only [glueSection_right, res_comp] using! hn

def gluedHom : M ⟶ N where
  val :=
    { app W := ModuleCat.ofHom (glueLinear f g hcover hfg W.unop)
      naturality {A B} i := by
        ext s
        exact (glueSection_naturality f g hcover hfg i.unop.le s).symm }

 theorem gluedHom_left (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op (Scheme.Modules.Hom.app
      (gluedHom f g hcover hfg) W s) =
    f.app (W ⊓ U) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) :=
  glueSection_left f g hcover hfg W s
 theorem gluedHom_right (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op (Scheme.Modules.Hom.app
      (gluedHom f g hcover hfg) W s) =
    g.app (W ⊓ V) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) :=
  glueSection_right f g hcover hfg W s

end ModuleLocalGlue
end VasiuICM
#print axioms VasiuICM.ModuleLocalGlue.gluedHom
#print axioms VasiuICM.ModuleLocalGlue.gluedHom_left

namespace VasiuICM
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
variable {X : Scheme.{u}} (M N : X.Modules) {U V : X.Opens}

/-- Glue actual restricted module morphisms. Compatibility is tested on their literal
original section maps on all opens contained in the overlap. -/
def glueRestrictedModuleHoms
    (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
    (hcover : U ⊔ V = ⊤)
    (hcompat : ∀ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) (s : Γ(M,W)),
      openModuleHomApp M N U W φ hWU s = openModuleHomApp M N V W ψ hWV s) : M ⟶ N :=
  ModuleLocalGlue.gluedHom (ModuleLocalGlue.localMapOfRestrictedHom M N φ)
    (ModuleLocalGlue.localMapOfRestrictedHom M N ψ) hcover hcompat

theorem glueRestrictedModuleHoms_left
    (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
    (hcover : U ⊔ V = ⊤)
    (hcompat : ∀ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) (s : Γ(M,W)),
      openModuleHomApp M N U W φ hWU s = openModuleHomApp M N V W ψ hWV s)
    (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op
        (Scheme.Modules.Hom.app (glueRestrictedModuleHoms M N φ ψ hcover hcompat) W s) =
      openModuleHomApp M N U (W ⊓ U) φ inf_le_right
        (M.presheaf.map (homOfLE inf_le_left).op s) :=
  ModuleLocalGlue.gluedHom_left _ _ hcover hcompat W s

theorem glueRestrictedModuleHoms_right
    (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
    (hcover : U ⊔ V = ⊤)
    (hcompat : ∀ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) (s : Γ(M,W)),
      openModuleHomApp M N U W φ hWU s = openModuleHomApp M N V W ψ hWV s)
    (W : X.Opens) (s : Γ(M,W)) :
    N.presheaf.map (homOfLE inf_le_left).op
        (Scheme.Modules.Hom.app (glueRestrictedModuleHoms M N φ ψ hcover hcompat) W s) =
      openModuleHomApp M N V (W ⊓ V) ψ inf_le_right
        (M.presheaf.map (homOfLE inf_le_left).op s) :=
  ModuleLocalGlue.gluedHom_right _ _ hcover hcompat W s
end VasiuICM
#print axioms VasiuICM.glueRestrictedModuleHoms
