import RequestProject.Reuse.LiteralModelIntersectionPullback
import RequestProject.Vasiu.ActualLocalizedRefinedGeometry

/-! Literal source intersection normalized to the original A over the pair base.
The scalar cartesian input is independently produced by ControlledFullPairIntersection. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {A O F K₁ K₂ K₁₂ : Scheme}
  (a : A ⟶ O) (nu : F ⟶ O)
  (l : K₁₂ ⟶ K₁) (r : K₁₂ ⟶ K₂) (k₁ : K₁ ⟶ F) (k₂ : K₂ ⟶ F)
  (H : IsPullback l r k₁ k₂) (u : K₁₂ ⟶ O) (hu : (l ≫ k₁) ≫ nu = u)

def originalSourceIntersectionIso :
    pullback a u ≅
      pullback (pullback.fst (pullback.snd a nu) k₁)
        (pullback.fst (pullback.snd a nu) k₂) :=
  (localizedRefinedModelFullIso a nu (l ≫ k₁) u hu).symm ≪≫
    (literalModelIntersection_isPullback (pullback.snd a nu) l r k₁ k₂ H).isoPullback

theorem originalSourceIntersectionIso_fst :
    (originalSourceIntersectionIso a nu l r k₁ k₂ H u hu).hom ≫ pullback.fst _ _ =
      (localizedRefinedModelFullIso a nu (l ≫ k₁) u hu).inv ≫
        literalModelIntersectionLeft (pullback.snd a nu) l k₁ := by
  simp only [originalSourceIntersectionIso,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,IsPullback.isoPullback_hom_fst]

theorem originalSourceIntersectionIso_snd :
    (originalSourceIntersectionIso a nu l r k₁ k₂ H u hu).hom ≫ pullback.snd _ _ =
      (localizedRefinedModelFullIso a nu (l ≫ k₁) u hu).inv ≫
        literalModelIntersectionRight (pullback.snd a nu) l r k₁ k₂ H := by
  simp only [originalSourceIntersectionIso,Iso.trans_hom,Iso.symm_hom,
    Category.assoc,IsPullback.isoPullback_hom_snd]

end VasiuICM
