import RequestProject.Vasiu.FilteredCubicChartTwoMonicPresentation

/-! Regularity of the literal homogeneous quotient coordinate X0/X2,
transported through the produced presentation with exact v-readback. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem filteredCubicChartTwo_zeroCoordinate_mem_nonZeroDivisors
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R) :
    homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0 ∈
      nonZeroDivisors (HomogeneousCubicChartRing
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2) := by
  let e := filteredCubicChartTwoEquivMonicQuotient a1 a2 a3 a4 a6
  have hv : e (homogeneousCubicChartCoordinate
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0) ∈
      nonZeroDivisors (AdjoinRoot (filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6)) := by
    dsimp only [e]
    rw [filteredCubicChartTwoEquivMonicQuotient_v]
    exact filteredCubicChartTwoMonicQuotient_v_regular a1 a2 a3 a4 a6
  apply mem_nonZeroDivisors_iff_right.mpr
  intro z hz
  apply e.injective
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_right.mp hv) (e z)
  simpa only [map_mul,map_zero] using! congrArg e hz

end VasiuICM
#print axioms VasiuICM.filteredCubicChartTwo_zeroCoordinate_mem_nonZeroDivisors
