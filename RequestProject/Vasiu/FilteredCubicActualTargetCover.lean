import RequestProject.Vasiu.HomogeneousCubicChartEquation
import RequestProject.Vasiu.HomogeneousCubicChartBasicOpen
import RequestProject.Vasiu.FilteredCubicTargetCoverAlgebra

/-! Target covers of the SAME literal global cubic and its quotient charts. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)

/-- The actual quotient class X0/X1 is a unit on cubic chart one. -/
theorem filteredCubic_chartOne_zeroCoordinate_isUnit :
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    IsUnit (homogeneousCubicChartCoordinate F hF 1 0) := by
  dsimp only
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  have heq := homogeneousCubicChart_coordinates_equation F hF 1
  have hc : homogeneousCubicChartCoordinate F hF 1 =
      ![homogeneousCubicChartCoordinate F hF 1 0,1,
        homogeneousCubicChartCoordinate F hF 1 2] := by
    funext i
    fin_cases i
    · rfl
    · exact homogeneousCubicChartCoordinate_self F hF 1
    · rfl
  rw [hc] at heq
  exact filteredWeierstrassCubic_middle_chart_isUnit
    (homogeneousCubicChartConstants F hF 1) a1 a2 a3 a4 a6 _ _ heq

/-- Chart one is contained in chart zero, for the actual global cubic. -/
theorem filteredCubic_chartOne_le_chartZero :
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    (homogeneousCubicChartToScheme F hF 1).opensRange ≤
      (homogeneousCubicChartToScheme F hF 0).opensRange := by
  dsimp only
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  intro x hx
  change x ∈ Set.range (homogeneousCubicChartToScheme F hF 1).base at hx
  obtain ⟨p,rfl⟩ := hx
  rw [homogeneousCubicChartToScheme_opensRange]
  change p ∈ homogeneousCubicChartToScheme F hF 1 ⁻¹ᵁ
    (homogeneousCubicSchemeι F hF ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X (0 : Fin 3)))
  rw [homogeneousCubicChartToScheme_preimage_coordinate_open]
  change homogeneousCubicChartCoordinate F hF 1 0 ∉ p.asIdeal
  intro hp
  exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hp
    (filteredCubic_chartOne_zeroCoordinate_isUnit a1 a2 a3 a4 a6))

/-- The genuine global cubic is covered by its zero and last charts. -/
theorem filteredCubic_chartZero_sup_chartTwo :
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    (homogeneousCubicChartToScheme F hF 0).opensRange ⊔
      (homogeneousCubicChartToScheme F hF 2).opensRange = ⊤ := by
  dsimp only
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  apply top_unique
  rw [← homogeneousCubicChartToScheme_cover F hF]
  apply iSup_le
  intro j
  fin_cases j
  · exact le_sup_left
  · exact (filteredCubic_chartOne_le_chartZero a1 a2 a3 a4 a6).trans le_sup_left
  · exact le_sup_right

/-- In the actual quotient chart two, a Nakayama element congruent to one
modulo the literal coordinate ideal complements the chart-zero overlap. -/
theorem filteredCubic_actual_chartTwo_basicOpen_cover :
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    ∀ r : HomogeneousCubicChartRing F hF 2,
      r - 1 ∈ Ideal.span ({homogeneousCubicChartCoordinate F hF 2 1,
        homogeneousCubicChartCoordinate F hF 2 0} : Set _) →
      PrimeSpectrum.basicOpen (homogeneousCubicChartCoordinate F hF 2 0) ⊔
        PrimeSpectrum.basicOpen r = ⊤ := by
  dsimp only
  intro r hr
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  have heq := homogeneousCubicChart_coordinates_equation F hF 2
  have hc : homogeneousCubicChartCoordinate F hF 2 =
      ![homogeneousCubicChartCoordinate F hF 2 0,
        homogeneousCubicChartCoordinate F hF 2 1,1] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact homogeneousCubicChartCoordinate_self F hF 2
  rw [hc] at heq
  exact filteredCubic_chartTwo_basicOpen_cover (homogeneousCubicChartConstants F hF 2)
    a1 a2 a3 a4 a6 _ _ r heq hr

end VasiuICM
#print axioms VasiuICM.filteredCubic_chartOne_zeroCoordinate_isUnit
#print axioms VasiuICM.filteredCubic_chartOne_le_chartZero
#print axioms VasiuICM.filteredCubic_chartZero_sup_chartTwo
#print axioms VasiuICM.filteredCubic_actual_chartTwo_basicOpen_cover
