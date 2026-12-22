import RequestProject.Vasiu.LocalFramesQuasicoherent
import RequestProject.Vasiu.IdentityDivisorModules

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ORIGINAL identity-divisor module is genuinely quasicoherent and
finitely presented from its constructed local frames, over every original
base. No quasicoherence, global frame, or base-change conclusion is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

private theorem identityDivisor_localFrames (n : ℕ) :
    ∀ x : A.carrier, ∃ U : A.carrier.Opens, x ∈ U ∧
      ∃ ξ : Γ(A.identityDivisorModule n,U), Scheme.Modules.IsFrameOn ξ U := by
  intro x
  obtain ⟨U,hx,t,ht,hI,ξ,hξ,hinc,η,hη,hpair⟩ := A.identity_divisor_module_localFrames n x
  exact ⟨U.1,hx,η,hη⟩

theorem identityDivisorModule_isQuasicoherent (n : ℕ) :
    (A.identityDivisorModule n).IsQuasicoherent :=
  LocalFrames.isQuasicoherent_of_localFrames _ (A.identityDivisor_localFrames n)

theorem identityDivisorModule_isFinitePresentation (n : ℕ) :
    SheafOfModules.IsFinitePresentation.{u,u,u} (A.identityDivisorModule n) :=
  LocalFrames.isFinitePresentation_of_localFrames _ (A.identityDivisor_localFrames n)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule_isQuasicoherent
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule_isFinitePresentation
