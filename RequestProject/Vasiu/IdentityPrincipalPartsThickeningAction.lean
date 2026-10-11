import RequestProject.Vasiu.IdentityPrincipalPartsGlobalAnnihilator
import Mathlib.Algebra.Module.Torsion.Basic

/-! # The actual identity-thickening ring acts on principal-parts sections

Every original affine section module carries the quotient-ring action
forced by the proved annihilation. The action of a residue class is
exactly multiplication by its original representative.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_isTorsionBy_ideal_power
    (n : ℕ) (U : A.carrier.affineOpens) :
    Module.IsTorsionBySet Γ(A.carrier, U.1) Γ(A.identityPrincipalPartsModule n, U.1)
      ((A.one.ker ^ n).ideal U) := by
  intro z a
  let s := ((A.one.ker ^ n).toModulesSectionsEquiv U).symm a
  have hs : Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 s =
      (a : Γ(A.carrier, U.1)) := by
    rw [← (A.one.ker ^ n).toModulesSectionsEquiv_coe U s]
    exact congrArg Subtype.val (((A.one.ker ^ n).toModulesSectionsEquiv U).apply_symm_apply a)
  have hz := A.identityPrincipalParts_ideal_section_smul_eq_zero n U.1 s z
  rwa [hs] at hz

def identityPrincipalPartsThickeningModule (n : ℕ) (U : A.carrier.affineOpens) :
    Module (Γ(A.carrier, U.1) ⧸ (A.one.ker ^ n).ideal U)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
  (A.identityPrincipalParts_isTorsionBy_ideal_power n U).module

theorem identityPrincipalPartsThickening_mk_smul
    (n : ℕ) (U : A.carrier.affineOpens) (a : Γ(A.carrier, U.1))
    (z : Γ(A.identityPrincipalPartsModule n, U.1)) :
    letI := A.identityPrincipalPartsThickeningModule n U
    Ideal.Quotient.mk ((A.one.ker ^ n).ideal U) a • z = a • z := by
  rfl

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_isTorsionBy_ideal_power
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsThickeningModule
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsThickening_mk_smul
