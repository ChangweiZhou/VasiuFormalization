import RequestProject.Vasiu.FiniteFramedBasicOpenLocalization
import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original identity-divisor global sections localize at every base
function, over arbitrary affine base. The finite framed cover is produced;
no localization or pushforward quasicoherence premise is inserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_sections_basicOpen_isLocalizedModule (n : ℕ) (r : Γ(S,⊤)) :
    IsLocalizedModule (.powers r)
      (ActualCech.restrict A.hom (A.identityDivisorModule n)
        (show A.hom ⁻¹ᵁ S.basicOpen r ≤ ⊤ from le_top)) := by
  obtain ⟨I,U,η,hcover,hη,haff,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover n
  exact ActualCech.finite_framed_basicOpen_isLocalizedModule
    A.hom (A.identityDivisorModule n) U hcover η hη haff r
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_sections_basicOpen_isLocalizedModule
