import RequestProject.Vasiu.PolynomialSegreGluedMap

/-! The actual Segre morphism preserves the original coefficient-base
structure, with both literal product projections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra segreCoordinateChartAlgebra
variable (σ τ : Type) (R : Type u) [CommRing R]

theorem polynomialSegreChartToProj_structure (i : σ) (j : τ) :
    polynomialSegreChartToProj (R := R) i j ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec (σ × τ) R =
        Spec.map (CommRingCat.ofHom (algebraMap R (PolynomialSegreChartTensor (R := R) i j))) := by
  change (Spec.map (CommRingCat.ofHom (polynomialSegreChartMap (R := R) i j)) ≫
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R (i,j)) one_pos) ≫ _ = _
  rw [Category.assoc,FiniteCoordinate.polynomialProjectiveSpace_chart_structure,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact polynomialSegreChartMap_constant (R := R) i j r

theorem polynomialSegreProductChart_structure (i : σ) (j : τ) :
    polynomialSegreProductChart (R := R) i j ≫
      (pullback.fst (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R) ≫
          FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R) =
        Spec.map (CommRingCat.ofHom (algebraMap R (PolynomialSegreChartTensor (R := R) i j))) := by
  rw [← Category.assoc,polynomialSegreProductChart_fst,Category.assoc,
    polynomialCoordinateChartInclusion_structure,← Spec.map_comp]
  congr 1

theorem polynomialSegre_structure :
    polynomialSegre σ τ R ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec (σ × τ) R =
      pullback.fst (FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R)
        (FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R) ≫
          FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R := by
  apply (polynomialSegreSourceAffineCover σ τ R).openCover.hom_ext
  rintro ⟨i,j⟩
  change polynomialSegreProductChart (R := R) i j ≫ _ = _
  rw [← Category.assoc,polynomialSegre_chart,polynomialSegreChartToProj_structure]
  exact (polynomialSegreProductChart_structure σ τ R i j).symm

end VasiuICM
#print axioms VasiuICM.polynomialSegre_structure
