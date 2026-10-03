import RequestProject.Vasiu.WeierstrassCubicAffineSmooth
import RequestProject.Vasiu.StandardModularUniversalYChartInverse
import RequestProject.Vasiu.StandardModularUniversalYChartSmooth
import RequestProject.Vasiu.WeierstrassCubicChartCover
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smoothness of the actual universal projective cubic

The existing Z-chart and constructed Y-chart identify the actual restrictions
of the structure morphism with the smooth polynomial quotient algebras. Their
proved cover then gives smoothness over the original integral moduli base.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory
open StandardModularIntegralLevelThree (universalCurve)

variable (R : Type) [CommRing R]

private theorem zOpen_smooth :
    Smooth ((zOpen R).ι ≫ projectiveCurveToBase R) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) (zChartIso R).inv,
    zChartIso_over]
  rw [affineCurveToBase, HasRingHomProperty.Spec_iff (P := @Smooth)]
  letI := StandardModularIntegralLevelThree.universalCurve_isElliptic R
  exact RingHom.smooth_algebraMap.mpr
    (WeierstrassCubic.affineCoordinateRing_smooth (universalCurve R))

private theorem yOpen_smooth :
    Smooth ((Proj.basicOpen (WeierstrassCubic.degree (universalCurve R))
      (WeierstrassCubicYChart.y (universalCurve R))).ι ≫ projectiveCurveToBase R) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    (WeierstrassCubicYChart.yChartIso (universalCurve R)).inv]
  change Smooth ((WeierstrassCubicYChart.yChartIso (universalCurve R)).inv ≫
    (Proj.basicOpen (WeierstrassCubic.degree (universalCurve R))
      (WeierstrassCubicYChart.y (universalCurve R))).ι ≫
        WeierstrassCubic.structureMorphism (universalCurve R))
  rw [WeierstrassCubicYChart.yChartIso_over,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr
    (WeierstrassCubicYChart.universal_yAffineRing_smooth R)

/-- Smoothness of the constructed universal cubic over its actual integral moduli base. -/
theorem projectiveCurveToBase_smooth : Smooth (projectiveCurveToBase R) := by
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
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) U hU
  intro i
  fin_cases i
  · exact yOpen_smooth R
  · exact zOpen_smooth R

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.projectiveCurveToBase_smooth
