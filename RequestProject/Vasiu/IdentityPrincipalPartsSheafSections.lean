import RequestProject.Vasiu.OriginalAffineFrameSectionQuotient
import RequestProject.Vasiu.IdentityDivisorExactSequence
import RequestProject.Vasiu.IdentityDivisorLocalPrincipalParts

/-! # Original affine sections of the actual identity principal-parts sheaf

The actual sheaf cokernel has sections C/(t^n) on the produced original
Cartier chart. The comparison respects the original sheaf projection and
the scalar coefficient of a positive-divisor frame multiple.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identity_principal_parts_sheaf_sections
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ η : Γ(A.identityDivisorModule n, U.1),
          Scheme.Modules.IsFrameOn η U.1 ∧
          ∃ E : Γ(A.identityPrincipalPartsModule n, U.1)
              ≃ₗ[Γ(A.carrier, U.1)] Γ(A.carrier, U.1) ⧸ Ideal.span {t ^ n},
            ∀ a : Γ(A.carrier, U.1),
              E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
                (HSMul.hSMul (α := Γ(A.carrier, U.1))
                  (β := Γ(A.identityDivisorModule n, U.1)) a η)) =
                Ideal.Quotient.mk (Ideal.span {t ^ n}) a := by
  obtain ⟨U, hx, t, ht, hI, η, hη, E, hE⟩ :=
    A.identity_divisor_local_principal_parts n x
  let E₀ : Γ(A.identityPrincipalPartsModule n, U.1)
      ≃ₗ[Γ(A.carrier, U.1)] A.identityLocalPrincipalParts n U.1 :=
    originalAffineFrameCokernelSectionsEquiv (A.unitToIdentityDivisor n) U η hη
  refine ⟨U, hx, t, ht, hI, η, hη, E₀.trans E, ?_⟩
  intro a
  change E (E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 _)) = _
  have he : E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
      (HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) a η)) =
        Submodule.Quotient.mk
          (HSMul.hSMul (α := Γ(A.carrier, U.1))
            (β := Γ(A.identityDivisorModule n, U.1)) a η) :=
    originalAffineFrameCokernelSectionsEquiv_projection
      (A.unitToIdentityDivisor n) U η hη _
  rw [he]
  exact hE a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_sheaf_sections
