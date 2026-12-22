import RequestProject.Vasiu.OriginalCubicModelSmoothProper
import RequestProject.Vasiu.FilteredCubicDiscriminantUnit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem cubic_model_isElliptic_of_original_isomorphism
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    [IsIso g]
    (hover : g ≫ (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) = A.hom) :
    (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).IsElliptic := by
  letI : SmoothOfRelativeDimension 1 (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) :=
    (A.cubic_model_smooth_proper_of_original_isomorphism a1 a2 a3 a4 a6 g hover).1
  letI : Smooth (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) := SmoothOfRelativeDimension.smooth (n := 1) _
  exact filteredCubic_isElliptic S a1 a2 a3 a4 a6

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.cubic_model_isElliptic_of_original_isomorphism
