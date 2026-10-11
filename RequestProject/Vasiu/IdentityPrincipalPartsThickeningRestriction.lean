import RequestProject.Vasiu.IdentityPrincipalPartsThickeningAction

/-! # The identity-thickening action commutes with actual affine restriction -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

def identityThickeningAffineRestriction (n : ℕ)
    (U V : A.carrier.affineOpens) (hVU : V.1 ≤ U.1) :
    (Γ(A.carrier, U.1) ⧸ (A.one.ker ^ n).ideal U) →+*
      (Γ(A.carrier, V.1) ⧸ (A.one.ker ^ n).ideal V) :=
  Ideal.quotientMap ((A.one.ker ^ n).ideal V)
    (A.carrier.presheaf.map (homOfLE hVU).op).hom
    ((A.one.ker ^ n).ideal_le_comap_ideal hVU)

theorem identityPrincipalPartsThickening_restrict_smul (n : ℕ)
    (U V : A.carrier.affineOpens) (hVU : V.1 ≤ U.1) :
    letI := A.identityPrincipalPartsThickeningModule n U
    letI := A.identityPrincipalPartsThickeningModule n V
    ∀ (q : Γ(A.carrier, U.1) ⧸ (A.one.ker ^ n).ideal U)
      (z : Γ(A.identityPrincipalPartsModule n, U.1)),
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hVU).op (q • z) =
        A.identityThickeningAffineRestriction n U V hVU q •
          (A.identityPrincipalPartsModule n).presheaf.map (homOfLE hVU).op z := by
  letI := A.identityPrincipalPartsThickeningModule n U
  letI := A.identityPrincipalPartsThickeningModule n V
  intro q z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (A.identityPrincipalPartsModule n).map_smul (homOfLE hVU) a z

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityThickeningAffineRestriction
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsThickening_restrict_smul
