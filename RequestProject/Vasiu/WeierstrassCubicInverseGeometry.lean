import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionCommutativity
import RequestProject.Vasiu.WeierstrassCubicProjectiveNegationOrigin

/-! # The actual inverse pair and its affine domains -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual ordered pair (P,-P) in the original relative projective square. -/
def projectiveInversePair : projectiveScheme W ⟶
    pullback (structureMorphism W) (structureMorphism W) :=
  pullback.lift (𝟙 _) (projectiveNegation W) (by
    rw [Category.id_comp, projectiveNegation_over])

@[reassoc (attr := simp)] theorem projectiveInversePair_fst :
    projectiveInversePair W ≫ pullback.fst (structureMorphism W) (structureMorphism W) = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem projectiveInversePair_snd :
    projectiveInversePair W ≫ pullback.snd (structureMorphism W) (structureMorphism W) =
      projectiveNegation W := pullback.lift_snd _ _ _

@[simp] theorem projectiveInversePair_fst_apply (p : projectiveScheme W) :
    pullback.fst (structureMorphism W) (structureMorphism W) (projectiveInversePair W p) = p := by
  simpa only [Scheme.Hom.comp_apply] using!
    congrArg (fun f : projectiveScheme W ⟶ projectiveScheme W => f p) (projectiveInversePair_fst W)

@[simp] theorem projectiveInversePair_snd_apply (p : projectiveScheme W) :
    pullback.snd (structureMorphism W) (structureMorphism W) (projectiveInversePair W p) =
      projectiveNegation W p := by
  simpa only [Scheme.Hom.comp_apply] using!
    congrArg (fun f : projectiveScheme W ⟶ projectiveScheme W => f p) (projectiveInversePair_snd W)

theorem projectiveNegation_mem_affine_iff (p : projectiveScheme W) :
    projectiveNegation W p ∈ (affineChartInclusion W).opensRange ↔
      p ∈ (affineChartInclusion W).opensRange := by
  have hmap : ∀ q : projectiveScheme W, q ∈ (affineChartInclusion W).opensRange →
      projectiveNegation W q ∈ (affineChartInclusion W).opensRange := by
    intro q hq
    obtain ⟨r, rfl⟩ := Scheme.Hom.mem_opensRange.mp hq
    apply Scheme.Hom.mem_opensRange.mpr
    refine ⟨affineNegation W r, ?_⟩
    simpa only [Scheme.Hom.comp_apply] using!
      (congrArg (fun f : Spec (CommRingCat.of (AffineCoordinateRing W)) ⟶ projectiveScheme W =>
        f r) (projectiveNegation_affine W)).symm
  constructor
  · intro hp
    have h := hmap _ hp
    have he : projectiveNegation W (projectiveNegation W p) = p := by
      simpa only [Scheme.Hom.comp_apply] using!
        congrArg (fun f : projectiveScheme W ⟶ projectiveScheme W => f p)
          (projectiveNegation_involutive W)
    rwa [he] at h
  · exact hmap p

theorem projectiveInversePair_mem_affinePair (p : projectiveScheme W)
    (hp : p ∈ (affineChartInclusion W).opensRange) :
    projectiveInversePair W p ∈ (affinePairOpenInclusion W).opensRange := by
  rw [affinePairOpenInclusion_opensRange]
  change pullback.fst (structureMorphism W) (structureMorphism W) (projectiveInversePair W p) ∈
      (affineChartInclusion W).opensRange ∧
    pullback.snd (structureMorphism W) (structureMorphism W) (projectiveInversePair W p) ∈
      (affineChartInclusion W).opensRange
  simpa only [projectiveInversePair_fst_apply, projectiveInversePair_snd_apply,
    projectiveNegation_mem_affine_iff] using And.intro hp hp

theorem inversePair_oneAffine_first_affine {T : Scheme.{u}}
    (q : T ⟶ projectiveScheme W) (l : T ⟶ atLeastOneAffineAdditionScheme W)
    (hf : l ≫ atLeastOneAffineAdditionInclusion W = q ≫ projectiveInversePair W)
    (p : T) : q p ∈ (affineChartInclusion W).opensRange := by
  have hp := (le_of_eq (atLeastOneAffineAdditionOpen_eq W)) (l p).property
  have he := congrArg (fun f : T ⟶ pullback (structureMorphism W) (structureMorphism W) => f p) hf
  simp only [Scheme.Hom.comp_apply] at he
  change pullback.fst (structureMorphism W) (structureMorphism W)
      (atLeastOneAffineAdditionInclusion W (l p)) ∈ (affineChartInclusion W).opensRange ∨
    pullback.snd (structureMorphism W) (structureMorphism W)
      (atLeastOneAffineAdditionInclusion W (l p)) ∈ (affineChartInclusion W).opensRange at hp
  rw [he, projectiveInversePair_fst_apply, projectiveInversePair_snd_apply,
    projectiveNegation_mem_affine_iff] at hp
  exact hp.elim id id

end VasiuICM.WeierstrassCubic
