import RequestProject.Vasiu.FilteredCubicCoordinateRingSmooth
import RequestProject.Vasiu.WeierstrassFormallySmoothDiscriminantUnit

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual smooth cubic has unit native discriminant over the full base ring. -/
theorem filteredCubic_discriminant_isUnit
    (S : Scheme.{u}) [IsAffine S] (a1 a2 a3 a4 a6 : Γ(S,⊤))
    [Smooth (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S)] :
    IsUnit (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).Δ := by
  letI := filteredCubic_coordinateRing_smooth S a1 a2 a3 a4 a6
  exact weierstrass_discriminant_isUnit_of_formallySmooth _

theorem filteredCubic_isElliptic
    (S : Scheme.{u}) [IsAffine S] (a1 a2 a3 a4 a6 : Γ(S,⊤))
    [Smooth (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S)] :
    (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).IsElliptic :=
  ⟨filteredCubic_discriminant_isUnit S a1 a2 a3 a4 a6⟩

end VasiuICM
#print axioms VasiuICM.filteredCubic_discriminant_isUnit
#print axioms VasiuICM.filteredCubic_isElliptic
