import RequestProject.Vasiu.FrameCoordinateLocalMap
import RequestProject.Vasiu.EffectiveSectionCancellation
import RequestProject.Reuse.AnthropicModuleFrameIsomorphism

/-! A global isomorphism from matched effective sections and produced local
frames. Overlap agreement is proved by effective-section injectivity on the
actual subordinate opens; it is not a comparison premise. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM
open ModuleLocalGlue
variable {X : Scheme.{u}} (M N : X.Modules) {ι : Type v}

theorem exists_iso_of_matched_effective_frames
    (s : Γ(M,⊤)) (t : Γ(N,⊤))
    (htinj : ∀ W : X.Opens, Function.Injective
      (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection t) W))
    (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (p : ∀ i, Γ(M,U i)) (q : ∀ i, Γ(N,U i))
    (hp : ∀ i, Scheme.Modules.IsFrameOn (p i) (U i))
    (hq : ∀ i, Scheme.Modules.IsFrameOn (q i) (U i))
    (r : ∀ i, Γ(X,U i))
    (hs : ∀ i, M.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op s = r i • p i)
    (ht : ∀ i, N.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op t = r i • q i) :
    ∃ E : M ≅ N, Scheme.Modules.Hom.app E.hom ⊤ s = t := by
  let f (i : ι) : LocalMap M N (U i) := frameCoordinateLocalMap (p i) (q i) (hp i) (hq i)
  have hcompat : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (x : Γ(M,W)),
      (f i).app W hi x = (f j).app W hj x := by
    intro i j W hi hj x
    have hsW := congrArg (M.presheaf.map (homOfLE hi).op) (hs i)
    have htW := congrArg (N.presheaf.map (homOfLE hi).op) (ht i)
    rw [res_comp, M.map_smul] at hsW
    rw [res_comp, N.map_smul] at htW
    have hpresi := frameCoordinateLocalMap_preserves_section
      (p i) (q i) (hp i) (hq i) s t (r i) (hs i) (ht i) W hi
    have hpresj := frameCoordinateLocalMap_preserves_section
      (p j) (q j) (hp j) (hq j) s t (r j) (hs j) (ht j) W hj
    have hinj : Function.Injective (fun a : Γ(X,W) =>
        a • (X.presheaf.map (homOfLE hi).op (r i) •
          N.presheaf.map (homOfLE hi).op (q i))) := by
      rw [← htW]
      intro a b hab
      apply htinj W
      simpa only [Scheme.Modules.unitHomOfTopSection_app] using! hab
    have hfg : (f i).app W hi
        (X.presheaf.map (homOfLE hi).op (r i) • M.presheaf.map (homOfLE hi).op (p i)) =
        (f j).app W hj
        (X.presheaf.map (homOfLE hi).op (r i) • M.presheaf.map (homOfLE hi).op (p i)) := by
      rw [← hsW]
      exact hpresi.trans hpresj.symm
    have he := linearMap_eq_of_effective_frame ((f i).app W hi) ((f j).app W hj)
      (M.presheaf.map (homOfLE hi).op (p i))
      (N.presheaf.map (homOfLE hi).op (q i))
      (X.presheaf.map (homOfLE hi).op (r i))
      (hp i hi hi).2 (hq i hi hi).2 hinj hfg
    exact LinearMap.congr_fun he x
  let μ : M ⟶ N := ModuleCoverGlue.gluedHom U hcover f hcompat
  have hμ (i : ι) : Scheme.Modules.Hom.app μ (U i) (p i) = q i := by
    exact (ModuleCoverGlue.gluedHom_app_of_le U hcover f hcompat i (U i) le_rfl (p i)).trans
      (frameCoordinateLocalMap_frame (p i) (q i) (hp i) (hq i))
  letI : IsIso μ := Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top μ U hcover p q hp hq hμ
  refine ⟨asIso μ, ?_⟩
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  change Scheme.Modules.Hom.app μ ⊤ s = t
  apply F.eq_of_locally_eq' U ⊤ (fun i => homOfLE le_top) (by rw [hcover])
  intro i
  calc
    N.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op
        (Scheme.Modules.Hom.app μ ⊤ s) =
      Scheme.Modules.Hom.app μ (U i)
        (M.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op s) :=
      (AnthropicModuleFrameIsomorphism.app_map μ (show U i ≤ ⊤ from le_top) s).symm
    _ = (f i).app (U i) le_rfl
        (M.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op s) :=
      ModuleCoverGlue.gluedHom_app_of_le U hcover f hcompat i (U i) le_rfl _
    _ = N.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op t :=
      frameCoordinateLocalMap_preserves_section
        (p i) (q i) (hp i) (hq i) s t (r i) (hs i) (ht i) (U i) le_rfl

end VasiuICM
#print axioms VasiuICM.exists_iso_of_matched_effective_frames
