import RequestProject.Vasiu.OriginalPrincipalOverlapTransition
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Finite-presentation inputs for descending the literal localization
transition maps. Finite-presentation, not module finiteness, is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem affineAtlas_away_finitePresentation (U : A.carrier.affineOpens)
    (f : Γ(A.carrier,U.1)) :
    letI := A.hom.sectionsAlgebra U.1
    Algebra.FinitePresentation R (Localization.Away f) := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.affineAtlas_sections_finitePresentation U
  infer_instance

/-- The actual common section ring is finitely presented under its ORIGINAL
structural R action, via the exact localization equivalence already produced. -/
theorem affineAtlas_principal_sections_finitePresentation
    (U : A.carrier.affineOpens) (W : A.carrier.Opens) (hWU : W ≤ U.1)
    (f : Γ(A.carrier,U.1)) (hef : W = A.carrier.basicOpen f) :
    letI := A.hom.sectionsAlgebra W
    Algebra.FinitePresentation R Γ(A.carrier,W) := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra W
  letI := A.affineAtlas_away_finitePresentation U f
  exact Algebra.FinitePresentation.equiv (A.affineAtlasLocalizationEquiv U W hWU f hef)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_away_finitePresentation
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_principal_sections_finitePresentation
