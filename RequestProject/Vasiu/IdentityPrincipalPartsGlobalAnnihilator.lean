import RequestProject.Vasiu.IdealPrincipalPartsGlobalAnnihilator
import RequestProject.Vasiu.IdentityDivisorExactSequence

/-! # The original identity power annihilates actual principal parts globally

On every open, the literal inclusion of every section of the nth identity
ideal acts by zero on the original principal-parts sheaf sections.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityPrincipalParts_ideal_section_smul_eq_zero
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (U : A.carrier.Opens)
    (a : Γ((A.one.ker ^ n).toModules, U))
    (z : Γ(A.identityPrincipalPartsModule n, U)) :
    HSMul.hSMul (α := Γ(A.carrier, U)) (β := Γ(A.identityPrincipalPartsModule n, U))
      (Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U a) z = 0 :=
  (A.one.ker ^ n).principalParts_ideal_section_smul_eq_zero
    (A.identity_ideal_power_locally_regular n) U a z

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_ideal_section_smul_eq_zero
