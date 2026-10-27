import RequestProject.Vasiu.ModuleCoverHomGluing
import RequestProject.Reuse.AnthropicModuleFrameIsomorphism

/-! A genuine global isomorphism from compatible actual local morphisms
sending produced local frames to produced local frames. No local or global
isomorphism assumption is supplied. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X : Scheme.{u}} (M N : X.Modules) {ι : Type v}

theorem exists_moduleIso_of_cover_frames
    (U : ι → X.Opens) (hcover : iSup U = ⊤)
    (φ : ∀ i, M.restrict (U i).ι ⟶ N.restrict (U i).ι)
    (hcompat : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (s : Γ(M,W)),
      openModuleHomApp M N (U i) W (φ i) hi s =
      openModuleHomApp M N (U j) W (φ j) hj s)
    (p : ∀ i, Γ(M,U i)) (q : ∀ i, Γ(N,U i))
    (hp : ∀ i, Scheme.Modules.IsFrameOn (p i) (U i))
    (hq : ∀ i, Scheme.Modules.IsFrameOn (q i) (U i))
    (hφ : ∀ i, openModuleHomApp M N (U i) (U i) (φ i) le_rfl (p i) = q i) :
    ∃ E : M ≅ N, ∀ i (W : X.Opens) (hW : W ≤ U i) (s : Γ(M,W)),
      Scheme.Modules.Hom.app E.hom W s = openModuleHomApp M N (U i) W (φ i) hW s := by
  let μ := glueRestrictedModuleHomsCover M N U hcover φ hcompat
  have hμ (i : ι) : Scheme.Modules.Hom.app μ (U i) (p i) = q i := by
    exact (glueRestrictedModuleHomsCover_app M N U hcover φ hcompat i (U i) le_rfl (p i)).trans
      (hφ i)
  letI : IsIso μ := Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top μ U hcover p q hp hq hμ
  refine ⟨asIso μ, ?_⟩
  intro i W hW s
  exact glueRestrictedModuleHomsCover_app M N U hcover φ hcompat i W hW s

end VasiuICM
#print axioms VasiuICM.exists_moduleIso_of_cover_frames
