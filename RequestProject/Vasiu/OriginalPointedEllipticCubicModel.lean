import RequestProject.Vasiu.LocalizedPointedCubicModelPayload
import RequestProject.Vasiu.OriginalCubicModelElliptic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Enrich the SAME pointed original cubic model with its derived native
Weierstrass ellipticity. No discriminant or ellipticity premise is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra

def HasPointedEllipticCubicModel {T : Scheme.{u}} [IsAffine T]
    (B : AbelianSchemeCore T) : Prop :=
  ∃ (a1 a2 a3 a4 a6 : Γ(T,⊤))
    (g : B.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)),
    IsIso g ∧ g ≫ (homogeneousCubicSchemeι _ _ ≫
      threeProjectiveSpaceOverAffine T) = B.hom ∧
    B.one ≫ g = filteredCubicInfinity T a1 a2 a3 a4 a6 ∧
    (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6).IsElliptic

/-- The actual smooth original family supplies ellipticity of the native
Weierstrass curve with the very same coefficients and pointed cubic model. -/
theorem pointedEllipticCubicModel_of_pointed_model
    {T : Scheme.{u}} [IsAffine T] (B : AbelianSchemeCore T)
    [SmoothOfRelativeDimension 1 B.hom]
    (hmodel : HasPointedHomogeneousFilteredCubicModel B) :
    HasPointedEllipticCubicModel B := by
  obtain ⟨a1,a2,a3,a4,a6,g,hiso,hover,hpoint⟩ := hmodel
  letI : IsIso g := hiso
  exact ⟨a1,a2,a3,a4,a6,g,hiso,hover,hpoint,
    B.cubic_model_isElliptic_of_original_isomorphism a1 a2 a3 a4 a6 g hover⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedEllipticCubicModel_of_pointed_model
