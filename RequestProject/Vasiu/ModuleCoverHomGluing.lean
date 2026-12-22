import RequestProject.Vasiu.ModuleLocalHomGluing

/-! Arbitrary-cover version of the checked two-open module-Hom gluing pattern
in ModuleLocalHomGluing. The local maps act on the actual original sections
on every subordinate open. No affine-intersection or isomorphism premise. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM.ModuleCoverGlue
open ModuleLocalGlue
variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type v}
  (U : ι → X.Opens) (hcover : iSup U = ⊤)
  (f : ∀ i, LocalMap M N (U i))
  (hcompat : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (s : Γ(M,W)),
    (f i).app W hi s = (f j).app W hj s)

include hcover in
lemma cover_inter (W : X.Opens) : W ≤ ⨆ i, W ⊓ U i := by
  intro x hx
  have hu : x ∈ iSup U := by rw [hcover]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hu
  exact Opens.mem_iSup.mpr ⟨i,⟨hx,hi⟩⟩

include hcover hcompat in
lemma exists_glueSection (W : X.Opens) (s : Γ(M,W)) :
    ∃ z : Γ(N,W), ∀ i,
      N.presheaf.map (homOfLE (show W ⊓ U i ≤ W from inf_le_left)).op z =
        (f i).app (W ⊓ U i) inf_le_right
          (M.presheaf.map (homOfLE inf_le_left).op s) := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  let Wi : ι → X.Opens := fun i => W ⊓ U i
  let t (i : ι) : Γ(N,Wi i) := (f i).app (Wi i) inf_le_right
    (M.presheaf.map (homOfLE inf_le_left).op s)
  have ht : TopCat.Presheaf.IsCompatible F.1 Wi t := by
    intro i j
    change N.presheaf.map (homOfLE inf_le_left).op ((f i).app _ _ _) =
      N.presheaf.map (homOfLE inf_le_right).op ((f j).app _ _ _)
    rw [(f i).naturality, (f j).naturality]
    dsimp only [Wi]
    rw [res_comp M (show (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U i from inf_le_left)
      (show W ⊓ U i ≤ W from inf_le_left)]
    rw [res_comp M (show (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W ⊓ U j from inf_le_right)
      (show W ⊓ U j ≤ W from inf_le_left)]
    exact hcompat i j ((W ⊓ U i) ⊓ (W ⊓ U j))
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
      (M.presheaf.map (homOfLE
        (show (W ⊓ U i) ⊓ (W ⊓ U j) ≤ W from inf_le_left.trans inf_le_left)).op s)
  obtain ⟨z,hz,_⟩ := F.existsUnique_gluing' Wi W
    (fun i => homOfLE inf_le_left) (cover_inter U hcover W) t ht
  exact ⟨z,hz⟩

def glueSection (W : X.Opens) (s : Γ(M,W)) : Γ(N,W) :=
  Classical.choose (exists_glueSection U hcover f hcompat W s)

lemma glueSection_restrict (W : X.Opens) (s : Γ(M,W)) (i : ι) :
    N.presheaf.map (homOfLE (show W ⊓ U i ≤ W from inf_le_left)).op
      (glueSection U hcover f hcompat W s) =
    (f i).app (W ⊓ U i) inf_le_right
      (M.presheaf.map (homOfLE inf_le_left).op s) :=
  Classical.choose_spec (exists_glueSection U hcover f hcompat W s) i

include hcover in
lemma section_ext (W : X.Opens) (s t : Γ(N,W))
    (h : ∀ i, N.presheaf.map (homOfLE (show W ⊓ U i ≤ W from inf_le_left)).op s =
      N.presheaf.map (homOfLE inf_le_left).op t) : s = t := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i => W ⊓ U i) W
    (fun i => homOfLE inf_le_left) (cover_inter U hcover W) s t h

def glueLinear (W : X.Opens) : Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W) where
  toFun := glueSection U hcover f hcompat W
  map_add' a b := by
    apply section_ext U hcover W
    intro i
    simp only [glueSection_restrict, map_add]
  map_smul' r s := by
    apply section_ext U hcover W
    intro i
    simp only [glueSection_restrict, N.map_smul, M.map_smul, map_smul,
      RingHom.id_apply]

lemma glueSection_naturality {A B : X.Opens} (hAB : A ≤ B) (s : Γ(M,B)) :
    N.presheaf.map (homOfLE hAB).op (glueSection U hcover f hcompat B s) =
      glueSection U hcover f hcompat A (M.presheaf.map (homOfLE hAB).op s) := by
  apply section_ext U hcover A
  intro i
  have hn := congrArg (N.presheaf.map
    (homOfLE (show A ⊓ U i ≤ B ⊓ U i from inf_le_inf_right (U i) hAB)).op)
    (glueSection_restrict U hcover f hcompat B s i)
  rw [(f i).naturality] at hn
  simp only [res_comp] at hn
  simpa only [glueSection_restrict, res_comp] using! hn

def gluedHom : M ⟶ N where
  val :=
    { app W := ModuleCat.ofHom (glueLinear U hcover f hcompat W.unop)
      naturality {A B} i := by
        ext s
        exact (glueSection_naturality U hcover f hcompat i.unop.le s).symm }

 theorem gluedHom_app_of_le (i : ι) (W : X.Opens) (hW : W ≤ U i) (s : Γ(M,W)) :
    Scheme.Modules.Hom.app (gluedHom U hcover f hcompat) W s = (f i).app W hW s := by
  apply section_ext U hcover W
  intro j
  change N.presheaf.map (homOfLE inf_le_left).op
    (glueSection U hcover f hcompat W s) = _
  rw [glueSection_restrict, (f i).naturality]
  exact hcompat j i _ inf_le_right (inf_le_left.trans hW) _

end VasiuICM.ModuleCoverGlue
namespace VasiuICM
open ModuleLocalGlue
variable {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens)
    (hcover : iSup U = ⊤)
    (φ : ∀ i, M.restrict (U i).ι ⟶ N.restrict (U i).ι)
    (hcompat : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (s : Γ(M,W)),
      openModuleHomApp M N (U i) W (φ i) hi s =
      openModuleHomApp M N (U j) W (φ j) hj s)

def glueRestrictedModuleHomsCover : M ⟶ N :=
  ModuleCoverGlue.gluedHom U hcover
    (fun i => localMapOfRestrictedHom M N (φ i)) hcompat

 theorem glueRestrictedModuleHomsCover_app (i : ι) (W : X.Opens)
    (hW : W ≤ U i) (s : Γ(M,W)) :
    Scheme.Modules.Hom.app (glueRestrictedModuleHomsCover M N U hcover φ hcompat) W s =
      openModuleHomApp M N (U i) W (φ i) hW s :=
  ModuleCoverGlue.gluedHom_app_of_le U hcover
    (fun i => localMapOfRestrictedHom M N (φ i)) hcompat i W hW s

end VasiuICM
#print axioms VasiuICM.glueRestrictedModuleHomsCover
#print axioms VasiuICM.glueRestrictedModuleHomsCover_app
