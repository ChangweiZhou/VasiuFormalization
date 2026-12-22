import RequestProject.Vasiu.OriginalDivisorEvalCoordinates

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
  [SmoothOfRelativeDimension 1 A.hom]

/-- Evaluation in shared actual ideal-power frames is multiplicative for the
actual globally glued divisor product. -/
theorem identityDivisor_product_frameCoefficient
    (m n : ℕ) (U : A.carrier.Opens) (t : Γ(A.carrier,U))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,U))
    (ξm : Γ((A.one.ker ^ m).toModules,U)) (hm : IsFrameOn ξm U)
    (ξn : Γ((A.one.ker ^ n).toModules,U)) (hn : IsFrameOn ξn U)
    (ξmn : Γ((A.one.ker ^ (m+n)).toModules,U)) (hmn : IsFrameOn ξmn U)
    (hξm : Hom.app (A.one.ker ^ m).toModulesι U ξm = t^m)
    (hξn : Hom.app (A.one.ker ^ n).toModulesι U ξn = t^n)
    (hξmn : Hom.app (A.one.ker ^ (m+n)).toModulesι U ξmn = t^(m+n))
    (s : Γ(A.identityDivisorModule m,U)) (z : Γ(A.identityDivisorModule n,U)) :
    A.identityDivisorFrameCoefficient (m+n) U ξmn
      ((A.identityDivisorBilinearProduct m n).app U le_top s z) =
      A.identityDivisorFrameCoefficient m U ξm s *
        A.identityDivisorFrameCoefficient n U ξn z := by
  have hu (k : ℕ) (ξ : Γ((A.one.ker ^ k).toModules,U)) (hξ : IsFrameOn ξ U)
      (hi : Hom.app (A.one.ker ^ k).toModulesι U ξ = t^k) :
      Hom.app (A.unitToIdentityDivisor k) U (1 : Γ(A.carrier,U)) =
        t^k • dualFrame ξ hξ := by
    change Hom.app (A.one.ker ^ k).unitToDualModules U (1 : Γ(A.carrier,U)) = _
    rw [(A.one.ker ^ k).unitToDualModules_app_one_dualFrame ξ hξ,hi]
  rw [A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate (m+n) U ξmn hmn,
    A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate m U ξm hm,
    A.identityDivisorFrameCoefficient_eq_dualFrameCoordinate n U ξn hn]
  exact A.identityDivisor_product_frameCoordinates m n U t ht
    (dualFrame ξm hm) (isFrameOn_dualFrame ξm hm)
    (dualFrame ξn hn) (isFrameOn_dualFrame ξn hn)
    (dualFrame ξmn hmn) (isFrameOn_dualFrame ξmn hmn)
    (hu m ξm hm hξm) (hu n ξn hn hξn) (hu (m+n) ξmn hmn hξmn) s z

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_product_frameCoefficient
