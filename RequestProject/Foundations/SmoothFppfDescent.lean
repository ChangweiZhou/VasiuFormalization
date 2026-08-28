import RequestProject.Foundations.ExtensionCotangentBaseChange
import RequestProject.Verified.FppfMorphismDescent

/-!
# Smoothness descends along fppf covers

The algebraic faithfully-flat descent theorem in
`ExtensionCotangentBaseChange` gives scheme-theoretic descent along fpqc
morphisms.  An fppf morphism need not itself be affine or quasi-compact, so it
does not directly fit that theorem.  Locally on an affine target, however,
`exists_affine_refinement_of_fppf` supplies an affine flat surjective
refinement.  Pulling smoothness through that refinement and using target
locality proves the full fppf statement.
-/

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM.FlatBaseChange

universe u

/-- If the pullback of `f` along `q` is smooth, the same holds after replacing
`q` by any morphism factoring through it. -/
private theorem smooth_pullback_snd_of_factor
    {X Y Z W : Scheme.{u}} (f : X ⟶ Z) (q : Y ⟶ Z) (v : W ⟶ Y)
    (h : Smooth (pullback.snd f q)) :
    Smooth (pullback.snd f (v ≫ q)) := by
  have hpull : Smooth (pullback.snd (pullback.snd f q) v) :=
    MorphismProperty.pullback_snd (P := @Smooth) _ _ h
  have hcomp :
      (pullbackLeftPullbackSndIso f q v).hom ≫ pullback.snd f (v ≫ q) =
        pullback.snd (pullback.snd f q) v :=
    pullbackLeftPullbackSndIso_hom_snd f q v
  rw [← hcomp] at hpull
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    (pullbackLeftPullbackSndIso f q v).hom _).mp hpull

/-- Smoothness descent along an fppf cover when the target is affine. -/
private theorem smooth_of_pullback_snd_of_fppf_of_isAffine
    {X Y Z : Scheme.{u}} [IsAffine Z] (f : X ⟶ Z) (q : Y ⟶ Z)
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q]
    (h : Smooth (pullback.snd f q)) : Smooth f := by
  obtain ⟨W, v, p, hW, hpf, hps, hvq⟩ :=
    VasiuICM.FpqcDescent.exists_affine_refinement_of_fppf q
  letI := hW
  letI := hpf
  letI := hps
  haveI : IsAffineHom p := isAffineHom_of_isAffine p
  have hsmooth : Smooth (pullback.snd f (v ≫ q)) :=
    smooth_pullback_snd_of_factor f q v h
  rw [hvq] at hsmooth
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (f := f) (g := p) ⟨⟨hps, hpf⟩, inferInstance⟩ hsmooth

/-- **Smoothness descends along an fppf cover.**

If `q : Y ⟶ Z` is flat, surjective and locally of finite presentation, and
the base change of `f : X ⟶ Z` along `q` is smooth, then `f` is smooth.
No affineness or quasi-compactness hypothesis is imposed on `q`. -/
theorem smooth_of_pullback_snd_of_fppf
    {X Y Z : Scheme.{u}} (f : X ⟶ Z) (q : Y ⟶ Z)
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q]
    (h : Smooth (pullback.snd f q)) : Smooth f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Smooth) Z.affineCover]
  intro i
  let u := Z.affineCover.f i
  let qi := pullback.snd q u
  haveI : Flat qi := MorphismProperty.pullback_snd (P := @Flat) _ _ inferInstance
  haveI : Surjective qi :=
    MorphismProperty.pullback_snd (P := @Surjective) _ _ inferInstance
  haveI : LocallyOfFinitePresentation qi :=
    MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ inferInstance
  apply smooth_of_pullback_snd_of_fppf_of_isAffine
      (pullback.snd f u) qi
  have hsmooth : Smooth (pullback.snd f (pullback.fst q u ≫ q)) :=
    smooth_pullback_snd_of_factor f q (pullback.fst q u) h
  dsimp only [qi, u]
  rw [pullback.condition] at hsmooth
  have hcomp :
      (pullbackLeftPullbackSndIso f u qi).hom ≫ pullback.snd f (qi ≫ u) =
        pullback.snd (pullback.snd f u) qi :=
    pullbackLeftPullbackSndIso_hom_snd f u qi
  rw [← hcomp]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    (pullbackLeftPullbackSndIso f u qi).hom _).mpr hsmooth

end VasiuICM.FlatBaseChange
