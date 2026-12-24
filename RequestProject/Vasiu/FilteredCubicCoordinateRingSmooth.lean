import RequestProject.Vasiu.FilteredCubicChartZeroCoordinateRing
import RequestProject.Vasiu.CubicChartStructuralConstants
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Smoothness of the actual cubic structure gives smoothness of its native
Weierstrass coordinate algebra, through the literal quotient constants. -/
theorem filteredCubic_coordinateRing_smooth
    (S : Scheme.{u}) [IsAffine S] (a1 a2 a3 a4 a6 : Γ(S,⊤))
    [Smooth (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S)] :
    Algebra.Smooth Γ(S,⊤)
      (WeierstrassCurve.Affine.CoordinateRing
        (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)) := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  let ρ := homogeneousCubicChartConstants F hF 0
  have hspec : Smooth (Spec.map (CommRingCat.ofHom ρ)) := by
    rw [← homogeneousCubicChartToScheme_toSpec F hF 0]
    have he : homogeneousCubicChartToScheme F hF 0 ≫ homogeneousCubicSchemeι F hF ≫
        threeProjectiveSpaceToSpec Γ(S,⊤) =
        homogeneousCubicChartToScheme F hF 0 ≫
          (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) ≫
            S.isoSpec.hom := by
      simp only [threeProjectiveSpaceOverAffine,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [he]
    infer_instance
  have hρ : ρ.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hspec
  letI : Algebra Γ(S,⊤) (HomogeneousCubicChartRing F hF 0) := ρ.toAlgebra
  letI : Algebra.Smooth Γ(S,⊤) (HomogeneousCubicChartRing F hF 0) := hρ
  let e : HomogeneousCubicChartRing F hF 0 ≃ₐ[Γ(S,⊤)]
      WeierstrassCurve.Affine.CoordinateRing
        (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) :=
    AlgEquiv.ofCommutes (e := filteredCubicChartZeroEquivCoordinateRing a1 a2 a3 a4 a6)
      (fun r => filteredCubicChartZeroEquivCoordinateRing_constant a1 a2 a3 a4 a6 r)
  exact Algebra.Smooth.of_equiv e

end VasiuICM
#print axioms VasiuICM.filteredCubic_coordinateRing_smooth
