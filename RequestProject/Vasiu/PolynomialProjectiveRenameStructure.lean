import RequestProject.Vasiu.PolynomialProjectiveRenameIso
import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveSpaceStructure

/-! The constructed projective rename isomorphism preserves the ORIGINAL
coefficient structure, checked on its actual standard affine cover. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ τ : Type} (R : Type u) [CommRing R]

theorem polynomialProjectiveRename_structure (e : σ ≃ τ) :
    polynomialProjectiveRename R e ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec τ R =
      FiniteCoordinate.polynomialProjectiveSpaceToSpec σ R := by
  apply (polynomialProjectiveCoordinateOpenCover R σ).hom_ext
  intro j
  change Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos ≫ _ =
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos ≫ _
  rw [← Category.assoc,polynomialProjectiveRename_chart]
  simp only [polynomialProjectiveRenameChart,Category.assoc,
    FiniteCoordinate.polynomialProjectiveSpace_chart_structure]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (polynomialCoordinateRenameEquiv R e j).symm
    (polynomialCoordinateAwayConstants (R := R) (e j) r) =
      polynomialCoordinateAwayConstants (R := R) j r
  apply (polynomialCoordinateRenameEquiv R e j).injective
  rw [RingEquiv.apply_symm_apply]
  exact (polynomialCoordinateRenameEquiv_constants R e j r).symm

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveRename_structure
