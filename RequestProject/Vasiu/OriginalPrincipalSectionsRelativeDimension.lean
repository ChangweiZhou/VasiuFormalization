import RequestProject.Vasiu.OriginalAffineRelativeDimensionPrincipalCover
import RequestProject.Vasiu.OriginalPrincipalOverlapTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Standard-smooth relative dimension is transported to the actual principal
open section ring with the ORIGINAL structural base action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem affineAtlas_principal_sections_standardSmooth_relativeDimension
    (n : ℕ) (U : A.carrier.affineOpens) (f : Γ(A.carrier,U.1)) :
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra (A.carrier.basicOpen f)
    Algebra.IsStandardSmoothOfRelativeDimension n R (Localization.Away f) →
      Algebra.IsStandardSmoothOfRelativeDimension n R
        Γ(A.carrier,A.carrier.basicOpen f) := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra (A.carrier.basicOpen f)
  intro h
  letI := h
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := n)
    (R := R) (S := Localization.Away f) (T := Γ(A.carrier,A.carrier.basicOpen f))
    (A.affineAtlasLocalizationEquiv U (A.carrier.basicOpen f)
      (A.carrier.basicOpen_le f) f rfl)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_principal_sections_standardSmooth_relativeDimension
