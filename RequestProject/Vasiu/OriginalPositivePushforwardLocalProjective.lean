import RequestProject.Vasiu.LocalizedPositiveFiniteProjectiveSections
import RequestProject.Vasiu.OriginalDivisorOpenSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- On one produced neighborhood all positive ORIGINAL pushforward section
modules are finite, finitely presented and projective over Γ(S,V). -/
theorem exists_original_positive_pushforward_local_projective
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧ ∀ n : ℕ,
      Module.Finite Γ(Spec (.of R),V.1)
        Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),V.1) ∧
      Module.FinitePresentation Γ(Spec (.of R),V.1)
        Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),V.1) ∧
      Module.Projective Γ(Spec (.of R),V.1)
        Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),V.1) := by
  obtain ⟨V,hs,hV⟩ := A.exists_localized_positive_nativeTop_finite_projective s
  refine ⟨V,hs,?_⟩
  intro n
  letI := (hV n).1
  letI := (hV n).2.2
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso V.1.ι (n+1)
  have h := A.identityDivisorOpenSections_finite_projective (n+1) V.1 J
  letI := h.1
  letI : IsNoetherianRing Γ(Spec (.of R),V.1) :=
    IsLocallyNoetherian.component_noetherian V
  exact ⟨h.1,Module.finitePresentation_of_finite _ _,h.2⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_original_positive_pushforward_local_projective
