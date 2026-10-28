import RequestProject.Vasiu.HomogeneousCubicChartFactorization
import RequestProject.Vasiu.ProjFromGlobalSectionsUnitChart
import RequestProject.Vasiu.ThreeCoordinatesLocalProj

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ACTUAL native projective map factors through the literal cubic
quotient chart when its normalized coordinates satisfy the cubic equation.
This establishes no gluing of the quotient charts into a global model. -/
theorem threeCoordinatesToProj_factors_cubic_chart
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom ρ a F = 0) :
    ∃ φ : X ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)),
      φ ≫ homogeneousCubicChartToBasicOpen F hF j ≫
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
          (MvPolynomial.X j)).ι = threeCoordinatesToProj X ρ a j hj := by
  have hu : IsUnit (a j) := by rw [hj]; exact isUnit_one
  refine ⟨homogeneousCoordinatesToCubicChart X ρ a j hu F hF hz, ?_⟩
  rw [← Category.assoc,homogeneousCoordinatesToCubicChart_fac]
  exact (fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart X ρ a j hu
    (threeCoordinates_map_irrelevant_eq_top ρ a j hj)).symm

end VasiuICM
#print axioms VasiuICM.threeCoordinatesToProj_factors_cubic_chart
