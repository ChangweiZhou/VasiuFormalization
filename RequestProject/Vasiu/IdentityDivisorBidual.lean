import RequestProject.Vasiu.ModuleBidualFrames
import RequestProject.Vasiu.IdentityDivisorModules
import RequestProject.Vasiu.IdentityNegativeDivisorGlobalSections

/-! # The actual dual of the positive original identity divisor

The canonical evaluation map identifies the original ideal power with the
dual of O(n[e]) on the original scheme. This uses the produced local frames,
not an assumed line-bundle comparison or a cohomology input.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The canonical bidual map for the actual ideal power is an isomorphism. -/
theorem identity_ideal_power_toBidual_isIso (n : ℕ) :
    IsIso (Scheme.Modules.toBidual (A.one.ker ^ n).toModules) := by
  apply Scheme.Modules.toBidual_isIso_of_localFrames
  intro x
  obtain ⟨U, hx, t, ht, hI, ξ, hξ, hinc⟩ :=
    A.identity_ideal_power_module_localFrame n x
  exact ⟨U.1, hx, ξ, hξ⟩

/-- The dual of the actual positive divisor is the actual negative divisor. -/
def identityDivisorDualIsoNegative (n : ℕ) :
    Scheme.Modules.dual (A.identityDivisorModule n) ≅ (A.one.ker ^ n).toModules := by
  letI := A.identity_ideal_power_toBidual_isIso n
  exact (asIso (Scheme.Modules.toBidual (A.one.ker ^ n).toModules)).symm

/-- This compares actual section modules on every original open. -/
def identityDivisorDualSectionsEquiv (n : ℕ) (U : A.carrier.Opens) :
    Γ(Scheme.Modules.dual (A.identityDivisorModule n), U) ≃ₗ[Γ(A.carrier, U)]
      Γ((A.one.ker ^ n).toModules, U) :=
  ((SheafOfModules.evaluation A.carrier.ringCatSheaf (op U)).mapIso
    (A.identityDivisorDualIsoNegative n)).toLinearEquiv

/-- The actual dual positive-divisor H0 vanishes over integral bases. -/
theorem identityDivisor_dual_globalSection_eq_zero
    [AlgebraicGeometry.IsIntegral S] (n : ℕ) (hn : n ≠ 0)
    (s : Γ(Scheme.Modules.dual (A.identityDivisorModule n), ⊤)) : s = 0 := by
  apply (A.identityDivisorDualSectionsEquiv n ⊤).injective
  rw [LinearEquiv.map_zero]
  exact A.identity_negative_divisor_globalSection_eq_zero_of_integral_base n hn _

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorDualIsoNegative
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_dual_globalSection_eq_zero
