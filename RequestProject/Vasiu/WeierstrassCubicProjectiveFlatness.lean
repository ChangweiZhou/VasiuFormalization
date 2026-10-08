import RequestProject.Vasiu.WeierstrassCubicAffineRegularity
import RequestProject.Vasiu.WeierstrassCubicYFlatness
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Flatness of the original projective cubic over its coefficient ring -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Both actual chart rings are flat over A, so the original structure map is
flat. The proof uses the genuine Y/Z cover and its checked chart isomorphisms. -/
theorem projectiveScheme_structure_flat : Flat (structureMorphism W) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (inputProjectiveOpenCover W)).mpr
  intro b
  change Bool at b
  cases b
  · change Flat ((Proj.basicOpen (degree W) (z W)).ι ≫ structureMorphism W)
    let e := zChartIso W ≪≫
      (Scheme.Spec.mapIso (zChartRingEquiv W).toCommRingCatIso.op).symm
    apply (MorphismProperty.cancel_left_of_respectsIso @Flat e.inv _).mp
    change Flat (affineChartInclusion W ≫ structureMorphism W)
    rw [affineChartInclusion_over,HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (affineCoordinateRing_flat_over_base W)
  · change Flat ((Proj.basicOpen (degree W) (y W)).ι ≫ structureMorphism W)
    apply (MorphismProperty.cancel_left_of_respectsIso @Flat (yChartIso W).inv _).mp
    rw [← Category.assoc]
    change Flat (inputYChartInclusion W ≫ structureMorphism W)
    rw [inputYChartInclusion_over,HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr (yAffineRing_flat_over_base W)

end VasiuICM.WeierstrassCubic
