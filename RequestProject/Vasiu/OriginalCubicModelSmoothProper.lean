import RequestProject.Vasiu.OriginalCubicFactorizationIso

/-! Geometric properties of the SAME literal cubic structural morphism
are transported through the proved original-family isomorphism over the base. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem cubic_model_smooth_proper_of_original_isomorphism
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    [IsIso g]
    (hover : g ≫ (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) = A.hom) :
    SmoothOfRelativeDimension 1 (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) ∧
    IsProper (homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S) := by
  have he : homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫
        threeProjectiveSpaceOverAffine S = inv g ≫ A.hom := by
    rw [← hover]
    simp
  rw [he]
  constructor
  · exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (inv g ≫ A.hom))
  · infer_instance

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.cubic_model_smooth_proper_of_original_isomorphism
