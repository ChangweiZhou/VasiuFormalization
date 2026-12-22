import RequestProject.Vasiu.FiniteFreeLocalTrivializationPullback
import RequestProject.Vasiu.OriginalDivisorLocalTrivialization
import RequestProject.Vasiu.OriginalPositiveRelativeDivisorComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual positive identity-divisor pushforward on an arbitrary base change
of a noetherian affine abelian family has local free trivializations of the
expected rank. Target noetherianity, reducedness and flatness are unnecessary.
The comparison is the checked original relative divisor/base-change iso. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

theorem exists_identityDivisor_positive_baseChange_local_trivialization
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) (t : T) (n : ℕ) :
    ∃ W : T.Opens, t ∈ W ∧
      Nonempty ((((pushforward (A.baseChange g).hom).obj
        ((A.baseChange g).identityDivisorModule (n+1))).restrict W.ι) ≅
          SheafOfModules.free (R := W.toScheme.ringCatSheaf)
            (ULift.{u} (Fin (n+1)))) := by
  obtain ⟨U,hU,ht,⟨eU⟩⟩ :=
    A.exists_identityDivisor_positive_original_local_trivialization (g t) n
  obtain ⟨J,hJ,E,hE,hread⟩ := A.exists_identityDivisor_positive_relative_comparison n g
  refine ⟨g ⁻¹ᵁ U, ht, ⟨?_⟩⟩
  exact pullbackComparisonOpenTrivialization g
    ((pushforward A.hom).obj (A.identityDivisorModule (n+1)))
    ((pushforward (A.baseChange g).hom).obj
      ((A.baseChange g).identityDivisorModule (n+1))) E U _ eU

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_baseChange_local_trivialization
