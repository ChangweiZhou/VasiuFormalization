import RequestProject.Vasiu.LocalizedOriginalPointedCubicIsomorphism
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
/-- An actual cubic isomorphism over an affine base, preserving the actual original identity section. -/
def HasPointedHomogeneousFilteredCubicModel {T : Scheme.{u}} [IsAffine T]
    (B : AbelianSchemeCore T) : Prop :=
  ∃ (a1 a2 a3 a4 a6 : Γ(T,⊤))
    (g : B.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)),
    IsIso g ∧ g ≫ (homogeneousCubicSchemeι _ _ ≫
      threeProjectiveSpaceOverAffine T) = B.hom ∧
    B.one ≫ g = filteredCubicInfinity T a1 a2 a3 a4 a6


theorem exists_localized_pointed_cubic_model_payload
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      HasPointedHomogeneousFilteredCubicModel (A.baseChange V.1.ι) := by
  obtain ⟨V,hs,hsm,O,x,y,a1,a2,a3,a4,a6,φ,g,hbases,hrel,
    hφ,hφglobal,hover,hg,hgover,hpoint,hiso,hclosed,hφclosed⟩ :=
      A.exists_localized_original_pointed_cubic_isomorphism s
  refine ⟨V,hs,?_⟩
  exact ⟨a1,a2,a3,a4,a6,g,hiso,hgover,hpoint⟩
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_pointed_cubic_model_payload
