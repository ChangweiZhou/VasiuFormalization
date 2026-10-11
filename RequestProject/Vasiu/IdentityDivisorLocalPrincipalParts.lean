import RequestProject.Vasiu.ModuleFramePrincipalParts
import RequestProject.Vasiu.IdentityDivisorCanonicalSection

/-! # Actual local principal parts of the original identity divisor

On a produced neighborhood of every original carrier point, the quotient
of positive-divisor sections by the actual canonical section map is the
literal quotient by t^n. A frame multiple has its own scalar coefficient
modulo t^n. This is the cokernel of the evaluated section map; global
liftability and a sheaf-cokernel section comparison are separate claims.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The literal local quotient by the evaluated canonical divisor map. -/
def identityLocalPrincipalParts (n : ℕ) (U : A.carrier.Opens) :=
  Γ(A.identityDivisorModule n, U) ⧸
    LinearMap.range (Scheme.Modules.unitMapOnSections (A.unitToIdentityDivisor n) U)

instance identityLocalPrincipalPartsAddCommGroup (n : ℕ) (U : A.carrier.Opens) :
    AddCommGroup (A.identityLocalPrincipalParts n U) :=
  Submodule.Quotient.addCommGroup _

instance identityLocalPrincipalPartsModule (n : ℕ) (U : A.carrier.Opens) :
    Module Γ(A.carrier, U) (A.identityLocalPrincipalParts n U) :=
  Submodule.Quotient.module _

/-- Produced original Cartier charts give explicit coordinates for their
actual local principal parts, for every power including zero. -/
theorem identity_divisor_local_principal_parts
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ η : Γ(A.identityDivisorModule n, U.1),
          Scheme.Modules.IsFrameOn η U.1 ∧
          ∃ E : A.identityLocalPrincipalParts n U.1
              ≃ₗ[Γ(A.carrier, U.1)] Γ(A.carrier, U.1) ⧸ Ideal.span {t ^ n},
            ∀ a : Γ(A.carrier, U.1),
              E (Submodule.Quotient.mk
                (HSMul.hSMul (α := Γ(A.carrier, U.1))
                  (β := Γ(A.identityDivisorModule n, U.1)) a η)) =
                Ideal.Quotient.mk (Ideal.span {t ^ n}) a := by
  obtain ⟨U, hx, t, ht, hI, ξ, hξ, hinc, η, hη, hpair, hcan⟩ :=
    A.identity_divisor_canonical_section_local n x
  refine ⟨U, hx, t, ht, hI, η, hη,
    Scheme.Modules.unitMapPrincipalPartsEquiv
      (A.unitToIdentityDivisor n) η hη (t ^ n) hcan, ?_⟩
  intro a
  exact Scheme.Modules.unitMapPrincipalPartsEquiv_mk_smul
    (A.unitToIdentityDivisor n) η hη (t ^ n) hcan a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityLocalPrincipalParts
#print axioms VasiuICM.AbelianSchemeCore.identity_divisor_local_principal_parts
