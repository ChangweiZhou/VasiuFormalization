import RequestProject.Vasiu.PolynomialSegreProductChart
import RequestProject.Vasiu.PolynomialProjectiveCoordinateAtlas
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable {R : Type u} [CommRing R] {σ τ : Type}

theorem polynomialSegreProductChart_opensRange (i : σ) (j : τ) :
    (polynomialSegreProductChart (R := R) i j).opensRange =
      (pullback.fst (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R)) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) ⊓
      (pullback.snd (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R)) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j) := by
  dsimp only [polynomialSegreProductChart]
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  have hi : Set.range (polynomialCoordinateChartInclusion (R := R) i) =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) : Set _) :=
    congrArg SetLike.coe (Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos)
  have hj : Set.range (polynomialCoordinateChartInclusion (R := R) j) =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X j) : Set _) :=
    congrArg SetLike.coe (Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule τ R)
      (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j) one_pos)
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_opensRange,Scheme.Pullback.range_map,hi,hj]
  rfl

/-- Every point of the actual relative product lies in one of the literal
source tensor charts, including the empty-index degenerate cases. -/
theorem polynomialSegreProductChart_cover (σ τ : Type) :
    (⨆ ij : σ × τ, (polynomialSegreProductChart (R := R) ij.1 ij.2).opensRange) = ⊤ := by
  simp only [polynomialSegreProductChart_opensRange,iSup_prod]
  simp only [← inf_iSup_eq,← iSup_inf_eq]
  simp only [← Scheme.Hom.preimage_iSup,polynomialProjectiveSpace_coordinate_cover_general,
    Scheme.Hom.preimage_top,inf_top_eq]

end VasiuICM
#print axioms VasiuICM.polynomialSegreProductChart_opensRange
#print axioms VasiuICM.polynomialSegreProductChart_cover
