import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.Vasiu.IdentityIdealModuleFrames

/-! # Actual positive identity-divisor module sheaves

The canonical dual of the actual nth identity-ideal module gives O_X(n[e]).
Its local frames are constructed from the already produced Cartier equations
on the entire original carrier. The positive and negative frames pair to
one, while the negative frame has literal image t^n in O_X.

This construction has no global H0, base-change, or Riemann-Roch hypothesis.
It does not assert those later global conclusions.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual module sheaf O_X(n[e]), defined as the canonical dual of the
literal nth identity-ideal module sheaf on the original carrier. -/
def identityDivisorModule (n : ℕ) : A.carrier.Modules :=
  Scheme.Modules.dual ((A.one.ker ^ n).toModules)

/-- Actual mutually dual local frames for both signs of every identity
multiple, constructed on the whole original abelian carrier. -/
theorem identity_divisor_module_localFrames [SmoothOfRelativeDimension 1 A.hom]
    (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ ξ : Γ((A.one.ker ^ n).toModules, U.1),
          Scheme.Modules.IsFrameOn ξ U.1 ∧
          Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = t ^ n ∧
          ∃ η : Γ(A.identityDivisorModule n, U.1),
            Scheme.Modules.IsFrameOn η U.1 ∧
            Scheme.Modules.localHomEval η ξ = (1 : Γ(A.carrier, U.1)) := by
  obtain ⟨U, hx, t, ht, hI, ξ, hξ, hinc⟩ :=
    A.identity_ideal_power_module_localFrame n x
  refine ⟨U, hx, t, ht, hI, ξ, hξ, hinc,
    Scheme.Modules.dualFrame ξ hξ, ?_, ?_⟩
  · exact Scheme.Modules.isFrameOn_dualFrame ξ hξ
  · exact Scheme.Modules.dualFrame_eval_frame ξ hξ

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorModule
#print axioms VasiuICM.AbelianSchemeCore.identity_divisor_module_localFrames
