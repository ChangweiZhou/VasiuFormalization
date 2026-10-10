import RequestProject.Vasiu.WeierstrassCubicProjectiveFlatness
import RequestProject.Vasiu.WeierstrassCubicAffineSmooth
import RequestProject.Vasiu.StandardModularUniversalYChartSmooth
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Crystalline.InvertibleMultiplicationEtale

/-! # Relative dimension and invertible torsion for every original elliptic cubic

The accepted smooth coordinate-ring presentations apply to any elliptic
Weierstrass equation. Their actual Y/Z cover proves relative dimension one;
the original affine identity chart then proves étaleness of invertible torsion.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

/-- Relative dimension one is proved on the original projective scheme. -/
theorem projectiveScheme_structure_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (structureMorphism W) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (inputProjectiveOpenCover W)).mpr
  intro b
  change Bool at b
  cases b
  · change SmoothOfRelativeDimension 1
      ((Proj.basicOpen (degree W) (z W)).ι ≫ structureMorphism W)
    let e := zChartIso W ≪≫
      (Scheme.Spec.mapIso (zChartRingEquiv W).toCommRingCatIso.op).symm
    apply (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension 1) e.inv _).mp
    change SmoothOfRelativeDimension 1 (affineChartInclusion W ≫ structureMorphism W)
    rw [affineChartInclusion_over,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact affineCoordinateRing_locally_standardSmoothOfRelativeDimension W
  · change SmoothOfRelativeDimension 1
      ((Proj.basicOpen (degree W) (y W)).ι ≫ structureMorphism W)
    apply (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension 1) (yChartIso W).inv _).mp
    rw [← Category.assoc]
    change SmoothOfRelativeDimension 1 (inputYChartInclusion W ≫ structureMorphism W)
    rw [inputYChartInclusion_over,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact yAffineRing_locally_standardSmoothOfRelativeDimension W

/-- Invertible torsion is étale on the original group scheme of any elliptic cubic. -/
theorem projectiveCommGroupScheme_torsion_etale (n : ℕ) (hn : IsUnit (n : A)) :
    Etale ((projectiveCommGroupScheme W).torsion n).hom := by
  let G := projectiveCommGroupScheme W
  haveI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  have he : Set.range G.one.base ⊆ Set.range (inputYChartInclusion W).base := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(Spec.map (CommRingCat.ofHom (yOriginRingHom W))).base x, ?_⟩
    rfl
  exact G.etale_torsion_of_isUnit_of_affineUnitNeighborhood
    (CommRingCat.of (YAffineRing W)) (inputYChartInclusion W)
    (inputYChartInclusion_over W) he 1 n hn

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.projectiveCommGroupScheme_torsion_etale
