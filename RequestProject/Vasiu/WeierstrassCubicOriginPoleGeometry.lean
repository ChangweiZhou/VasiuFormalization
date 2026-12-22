import RequestProject.Vasiu.WeierstrassCubicOriginPoleCoordinates
import RequestProject.Vasiu.WeierstrassCubicInputYZTransition

/-! # The origin pole coordinates use the original projective overlap

The affine-coordinate map on the actual punctured origin neighbourhood
and its original Y-chart map give the same morphism to the original
projective cubic. The proof uses the existing homogeneous Y/Z transition.
It does not postulate a chart isomorphism or an overlap compatibility.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The original homogeneous quotient evaluated at the actual point [U:1:V]. -/
def puncturedOriginHomogeneous : CoordinateRing W →+* PuncturedOriginRing W :=
  (puncturedOriginYMap W).comp (dehomYCubic W)

theorem puncturedOriginHomogeneous_coord (i : Fin 3) :
    puncturedOriginHomogeneous W (coord W i) =
      ![puncturedOriginU W, 1, puncturedOriginV W] i := by
  fin_cases i <;>
    simp [puncturedOriginHomogeneous, coord, dehomYCubic_quotientMap,
      yDehomogenize, puncturedOriginU, puncturedOriginV, puncturedOriginYMap,
      originParameterU, originParameterV, affineU, affineV]

theorem puncturedOriginHomogeneous_base (a : A) :
    puncturedOriginHomogeneous W (quotientMap W (MvPolynomial.C a)) =
      puncturedOriginBase W a := by
  change puncturedOriginYMap W
    (dehomYCubic W (quotientMap W (MvPolynomial.C a))) = _
  rw [dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  change puncturedOriginYMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = _
  exact puncturedOriginYMap_base W a

/-- The original affine x and y are attached to the actual Y-chart puncture
through the original homogeneous Y/Z transition, over every coefficient ring. -/
theorem puncturedOriginAffine_projective :
    Spec.map (CommRingCat.ofHom (puncturedOriginYMap W)) ≫ inputYChartInclusion W =
      Spec.map (CommRingCat.ofHom (puncturedOriginAffine W)) ≫ affineChartInclusion W := by
  change Spec.map (CommRingCat.ofHom (puncturedOriginYMap W)) ≫
      (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  refine inputYz_compare W (puncturedOriginHomogeneous W) 1
    (puncturedOriginInvV W) ?_ ?_
    (puncturedOriginYMap W) (puncturedOriginAffine W) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [y, puncturedOriginHomogeneous_coord,
      WeierstrassCurve.Projective.fin3_def_ext, one_mul]
  · change puncturedOriginHomogeneous W (coord W 2) * puncturedOriginInvV W = 1
    rw [puncturedOriginHomogeneous_coord]
    exact puncturedOriginInvV_spec W
  · intro a
    rw [puncturedOriginYMap_base, puncturedOriginHomogeneous_base]
  · rw [puncturedOriginHomogeneous_coord]
    change puncturedOriginU W = puncturedOriginU W * 1
    rw [mul_one]
  · rw [puncturedOriginHomogeneous_coord]
    change puncturedOriginV W = puncturedOriginV W * 1
    rw [mul_one]
  · intro a
    rw [puncturedOriginAffine_base, puncturedOriginHomogeneous_base]
  · rw [puncturedOriginAffine_X, puncturedOriginHomogeneous_coord]
    rfl
  · rw [puncturedOriginAffine_Y, puncturedOriginHomogeneous_coord]
    change puncturedOriginInvV W = 1 * puncturedOriginInvV W
    rw [one_mul]

end VasiuICM.WeierstrassCubic
