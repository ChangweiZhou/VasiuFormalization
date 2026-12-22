import RequestProject.Vasiu.OriginalDivisorCorrectionLeadingOne
import RequestProject.Vasiu.OriginalDivisorLeadingProduct

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual evaluation coefficient is the coordinate in the actual dual frame. -/
theorem identityDivisorFrameCoefficient_eq_dualFrameCoordinate
    (n : ℕ) (U : A.carrier.Opens)
    (ξ : Γ((A.one.ker ^ n).toModules,U)) (hξ : IsFrameOn ξ U)
    (s : Γ(A.identityDivisorModule n,U)) :
    A.identityDivisorFrameCoefficient n U ξ s =
      (frameSelfEquiv (dualFrame ξ hξ) (isFrameOn_dualFrame ξ hξ)).symm s := by
  let e := frameSelfEquiv (dualFrame ξ hξ) (isFrameOn_dualFrame ξ hξ)
  let f := A.identityDivisorFrameCoefficientLinear n U ξ
  have hh := congrArg f (e.apply_symm_apply s)
  have he : f (e (e.symm s)) = e.symm s := by
    change f ((e.symm s) • dualFrame ξ hξ) = e.symm s
    rw [_root_.map_smul]
    have hf : f (dualFrame ξ hξ) = 1 := dualFrame_eval_frame ξ hξ
    rw [hf]
    exact mul_one _
  exact (he.symm.trans hh).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorFrameCoefficient_eq_dualFrameCoordinate
