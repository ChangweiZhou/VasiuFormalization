import RequestProject.Vasiu.FilteredCubicNativeYAffineEquiv
import RequestProject.Vasiu.FilteredCubicCoefficientInfinity
import RequestProject.Vasiu.WeierstrassCubicZeroSection

/-! Exact equality of the filtered infinity augmentation with the original
native Y-chart zero augmentation. This does not replace the canonical group
origin without a separate comparison to its defining morphism. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)

theorem filteredCubicNativeYAugmentation_readback :
    (WeierstrassCubicYChart.yAugmentation
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)).comp
      (filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6).toRingHom =
    filteredCubicInfinityEvaluation a1 a2 a3 a4 a6 := by
  apply homogeneousCubicChart_ringHom_ext _ _ 2
  · intro r
    simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,
      filteredCubicChartTwoEquivNativeYAffine_constant,
      WeierstrassCubicYChart.yAugmentation_quotientMap,
      filteredCubicInfinityEvaluation,homogeneousCubicChartEvaluation_constant,RingHom.id_apply]
    simp [WeierstrassCubicYChart.yEvalZero]
  · intro i
    simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,
      filteredCubicInfinityEvaluation,homogeneousCubicChartEvaluation_coordinate]
    fin_cases i
    · change WeierstrassCubicYChart.yAugmentation _
        (filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
          (homogeneousCubicChartCoordinate _
            (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0)) = 0
      rw [filteredCubicChartTwoEquivNativeYAffine_v,
        WeierstrassCubicYChart.yAugmentation_affineV]
    · change WeierstrassCubicYChart.yAugmentation _
        (filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
          (homogeneousCubicChartCoordinate _
            (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 1)) = 0
      rw [filteredCubicChartTwoEquivNativeYAffine_u,
        WeierstrassCubicYChart.yAugmentation_affineU]
    · change WeierstrassCubicYChart.yAugmentation _
        (filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
          (homogeneousCubicChartCoordinate _
            (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 2)) = 1
      rw [homogeneousCubicChartCoordinate_self,map_one,map_one]

end VasiuICM
#print axioms VasiuICM.filteredCubicNativeYAugmentation_readback
