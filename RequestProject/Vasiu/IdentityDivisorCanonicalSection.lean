import RequestProject.Vasiu.IdealDivisorModuleMap
import RequestProject.Vasiu.IdentityDivisorModules

/-! # The actual canonical section of the positive identity divisor

The inclusion of the literal nth identity ideal into the structure sheaf
induces the canonical map O_A to O_A(n[e]). The original Cartier equation
and paired frames identify its image of one with t^n times the positive
frame on a produced neighborhood of every original carrier point.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The canonical effective-divisor map induced by the actual identity-ideal inclusion. -/
def unitToIdentityDivisor (n : ℕ) :
    (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶
      A.identityDivisorModule n :=
  (A.one.ker ^ n).unitToDualModules

/-- The image of one has exactly the original local Cartier equation as
its coefficient, on a produced neighborhood of every point. -/
theorem identity_divisor_canonical_section_local
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ ξ : Γ((A.one.ker ^ n).toModules, U.1),
          Scheme.Modules.IsFrameOn ξ U.1 ∧
          Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = t ^ n ∧
          ∃ η : Γ(A.identityDivisorModule n, U.1),
            Scheme.Modules.IsFrameOn η U.1 ∧
            Scheme.Modules.localHomEval η ξ = (1 : Γ(A.carrier, U.1)) ∧
            Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
              (1 : Γ(A.carrier, U.1)) =
                HSMul.hSMul (α := Γ(A.carrier, U.1))
                  (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η := by
  obtain ⟨U, hx, t, ht, hI, ξ, hξ, hinc⟩ :=
    A.identity_ideal_power_module_localFrame n x
  refine ⟨U, hx, t, ht, hI, ξ, hξ, hinc,
    Scheme.Modules.dualFrame ξ hξ,
    Scheme.Modules.isFrameOn_dualFrame ξ hξ,
    Scheme.Modules.dualFrame_eval_frame ξ hξ, ?_⟩
  change Scheme.Modules.Hom.app (A.one.ker ^ n).unitToDualModules U.1
    (1 : Γ(A.carrier, U.1)) = _
  rw [(A.one.ker ^ n).unitToDualModules_app_one_dualFrame ξ hξ, hinc]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.unitToIdentityDivisor
#print axioms VasiuICM.AbelianSchemeCore.identity_divisor_canonical_section_local
