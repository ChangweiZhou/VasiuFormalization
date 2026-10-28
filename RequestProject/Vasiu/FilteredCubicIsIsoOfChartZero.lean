import RequestProject.Vasiu.FilteredCubicChartTwoCoordinateRegular
import RequestProject.Vasiu.CubicChartOverlapAwayInjectivity
import RequestProject.Vasiu.CubicChartSectionInjectiveIsIso
import RequestProject.Vasiu.FilteredCubicIsIsoOfCharts

/-! A closed immersion into the actual filtered cubic is an isomorphism
once its SAME chart-zero cartesian map is an isomorphism. The chart-two
kernel is detected by the proved regular literal coordinate X0/X2. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem filteredCubic_isIso_of_chartZero
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R) {X : Scheme.{u}}
    (g : X ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    [IsClosedImmersion g]
    (C : X.Opens) (U2 : X.affineOpens)
    (γ0 : C.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0)))
    (γ2 : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)))
    [IsIso γ0]
    (H0 : IsPullback γ0 C.ι (homogeneousCubicChartToScheme _ _ 0) g)
    (H2 : IsPullback γ2 U2.1.ι (homogeneousCubicChartToScheme _ _ 2) g) :
    IsIso g := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  letI : IsClosedImmersion γ2 :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H2.flip inferInstance
  have haway := cubicChartOriginalSectionMap_away_zero_injective F hF g C U2 γ0 γ2 H0 H2
  have hinj := ringHom_injective_of_awayMap_injective
    (cubicChartOriginalSectionMap U2.1 F hF 2 γ2)
    (homogeneousCubicChartCoordinate F hF 2 0)
    (filteredCubicChartTwo_zeroCoordinate_mem_nonZeroDivisors a1 a2 a3 a4 a6) haway
  letI : IsIso γ2 :=
    cubicChart_isIso_of_originalSectionMap_injective U2.1 F hF 2 γ2 hinj
  exact filteredCubic_isIso_of_cartesian_charts a1 a2 a3 a4 a6 g
    C.ι U2.1.ι γ0 γ2 H0 H2

end VasiuICM
#print axioms VasiuICM.filteredCubic_isIso_of_chartZero
