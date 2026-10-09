import RequestProject.Vasiu.StandardModularUniversalProjectiveSmooth

/-! # Relative dimension of the actual universal projective cubic

The derivative presentations on both genuine affine charts have relative dimension one.
The established Y/Z cover descends this property to the universal projective cubic itself.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory
open StandardModularIntegralLevelThree (universalCurve)

variable (R : Type) [CommRing R]

private theorem zOpen_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 ((zOpen R).ι ≫ projectiveCurveToBase R) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension 1) (zChartIso R).inv, zChartIso_over]
  rw [affineCurveToBase,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  letI := StandardModularIntegralLevelThree.universalCurve_isElliptic R
  exact WeierstrassCubic.affineCoordinateRing_locally_standardSmoothOfRelativeDimension
    (universalCurve R)

private theorem yOpen_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1
      ((Proj.basicOpen (WeierstrassCubic.degree (universalCurve R))
        (WeierstrassCubicYChart.y (universalCurve R))).ι ≫ projectiveCurveToBase R) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
    (WeierstrassCubicYChart.yChartIso (universalCurve R)).inv]
  change SmoothOfRelativeDimension 1
    ((WeierstrassCubicYChart.yChartIso (universalCurve R)).inv ≫
      (Proj.basicOpen (WeierstrassCubic.degree (universalCurve R))
        (WeierstrassCubicYChart.y (universalCurve R))).ι ≫
          WeierstrassCubic.structureMorphism (universalCurve R))
  rw [WeierstrassCubicYChart.yChartIso_over,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  letI := StandardModularIntegralLevelThree.universalCurve_isElliptic R
  exact WeierstrassCubicYChart.yAffineRing_locally_standardSmoothOfRelativeDimension
    (universalCurve R)

/-- The constructed universal cubic is smooth of relative dimension one over its
actual integral moduli base, with no external geometric hypotheses. -/
theorem projectiveCurveToBase_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (projectiveCurveToBase R) := by
  let U : Fin 2 → (projectiveCurve R).Opens :=
    ![Proj.basicOpen (WeierstrassCubic.degree (universalCurve R))
        (WeierstrassCubicYChart.y (universalCurve R)), zOpen R]
  have hU : iSup U = ⊤ := by
    have htwo : iSup U = U 0 ⊔ U 1 := by
      apply le_antisymm
      · apply iSup_le
        intro i
        fin_cases i
        · exact le_sup_left
        · exact le_sup_right
      · exact sup_le (le_iSup U 0) (le_iSup U 1)
    rw [htwo]
    exact WeierstrassCubic.y_z_basicOpen_cover (universalCurve R)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) U hU
  intro i
  fin_cases i
  · exact yOpen_smoothOfRelativeDimension R
  · exact zOpen_smoothOfRelativeDimension R

end VasiuICM.StandardModularUniversalProjectiveCurve
