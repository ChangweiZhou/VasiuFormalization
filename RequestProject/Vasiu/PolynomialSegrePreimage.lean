import RequestProject.Vasiu.PolynomialSegreGluedMap
import RequestProject.Vasiu.PolynomialSegreProductChartPreimage
import RequestProject.Vasiu.PolynomialSpecCoordinatesPreimage

/-! The inverse image of every target coordinate chart under the ACTUAL
glued Segre map is exactly the corresponding source tensor-chart range. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable (σ τ : Type) (R : Type u) [CommRing R]

theorem polynomialSegreChartToProj_preimage (i a : σ) (j b : τ) :
    polynomialSegreChartToProj (R := R) i j ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (a,b)) =
        PrimeSpectrum.basicOpen (polynomialSegreChartCoordinate (R := R) i j (a,b)) := by
  exact polynomialSpecCoordinatesToProj_preimage
    (algebraMap R (PolynomialSegreChartTensor (R := R) i j))
    (polynomialSegreChartCoordinate (R := R) i j) (i,j)
    (polynomialSegreChartCoordinate_pivot (R := R) i j) (a,b)

theorem polynomialSegre_preimage_basicOpen (a : σ) (b : τ) :
    polynomialSegre σ τ R ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (a,b)) =
        (polynomialSegreProductChart (R := R) a b).opensRange := by
  ext x
  have hx : x ∈ ⨆ ij : σ × τ, (polynomialSegreProductChart (R := R) ij.1 ij.2).opensRange := by
    rw [polynomialSegreProductChart_cover (R := R) σ τ]
    trivial
  obtain ⟨⟨i,j⟩,hij⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  change x ∈ Set.range (polynomialSegreProductChart (R := R) i j) at hij
  obtain ⟨y,rfl⟩ := hij
  change y ∈ polynomialSegreProductChart (R := R) i j ⁻¹ᵁ
      (polynomialSegre σ τ R ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (σ × τ) R) (MvPolynomial.X (a,b))) ↔
    y ∈ polynomialSegreProductChart (R := R) i j ⁻¹ᵁ
      (polynomialSegreProductChart (R := R) a b).opensRange
  rw [← Scheme.Hom.comp_preimage,polynomialSegre_chart,
    polynomialSegreChartToProj_preimage,polynomialSegreProductChart_preimage_chart]

end VasiuICM
#print axioms VasiuICM.polynomialSegre_preimage_basicOpen
