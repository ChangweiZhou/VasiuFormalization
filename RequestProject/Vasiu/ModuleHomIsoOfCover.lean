--  Direct application of existing cover section
-- gluing: local bijectivity on all subordinate opens gives a global sheaf iso.
import RequestProject.Vasiu.ModuleCoverHomGluing

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules

/-- No finiteness, affineness or cohomological assumptions. Only the actual
section maps of ONE globally defined morphism are tested locally. -/
theorem moduleHom_app_bijective_of_cover
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type v} (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (hlocal : ∀ i (W : X.Opens), W ≤ U i → Function.Bijective (Hom.app φ W))
    (W : X.Opens) : Function.Bijective (Hom.app φ W) := by
  classical
  have hn {A B : X.Opens} (hAB : A ≤ B) (s : Γ(M,B)) :
      Hom.app φ A (M.presheaf.map (homOfLE hAB).op s) =
        N.presheaf.map (homOfLE hAB).op (Hom.app φ B s) :=
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hAB).op) s
  constructor
  · intro x y hxy
    apply ModuleCoverGlue.section_ext U hcover W
    intro i
    apply (hlocal i (W ⊓ U i) inf_le_right).1
    rw [hn,hn,hxy]
  · intro s
    let Wi := fun i => W ⊓ U i
    have hlift (i : ι) : ∃ t : Γ(M,Wi i), Hom.app φ (Wi i) t =
        N.presheaf.map (homOfLE (show Wi i ≤ W from inf_le_left)).op s :=
      (hlocal i (Wi i) inf_le_right).2 _
    choose t ht using hlift
    let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
    have hc : TopCat.Presheaf.IsCompatible F.1 Wi t := by
      intro i j
      change M.presheaf.map (homOfLE inf_le_left).op (t i) =
        M.presheaf.map (homOfLE inf_le_right).op (t j)
      apply (hlocal i (Wi i ⊓ Wi j) (inf_le_left.trans inf_le_right)).1
      rw [hn,hn,ht i,ht j]
      simp only [ModuleLocalGlue.res_comp]
    obtain ⟨x,hx,hunique⟩ := F.existsUnique_gluing' Wi W
      (fun i => homOfLE inf_le_left) (ModuleCoverGlue.cover_inter U hcover W) t hc
    refine ⟨x,?_⟩
    apply ModuleCoverGlue.section_ext U hcover W
    intro i
    rw [← hn,hx i,ht i]

/-- The globally defined module morphism is an isomorphism. This glues no
arbitrary comparison choices and imposes no extra module hypotheses. -/
theorem moduleHom_isIso_of_cover
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type v} (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (hlocal : ∀ i (W : X.Opens), W ≤ U i → Function.Bijective (Hom.app φ W)) :
    IsIso φ := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (moduleHom_app_bijective_of_cover φ U hcover hlocal W)

end VasiuICM

#print axioms VasiuICM.moduleHom_isIso_of_cover
