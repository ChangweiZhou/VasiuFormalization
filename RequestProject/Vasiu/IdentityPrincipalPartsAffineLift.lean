import RequestProject.Vasiu.OriginalAffineFrameCokernel
import RequestProject.Vasiu.IdentityDivisorExactSequence
import RequestProject.Vasiu.IdentityDivisorLocalPrincipalParts

/-! # Actual affine local lifts of the original principal-parts sheaf

On a produced original Cartier chart, every section of the actual
principal-parts sheaf lifts to the positive divisor module. This is an
affine local conclusion; it does not assert global liftability.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Every original point has an actual affine chart on which the original
principal-parts projection is surjective on sections, for every power. -/
theorem exists_identity_principal_parts_affine_lift
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) (x : A.carrier) :
    ∃ U : A.carrier.affineOpens, x ∈ U.1 ∧
      Function.Surjective
        ((moduleSpecΓFunctor (R := Γ(A.carrier, U.1))).map
          ((Scheme.Modules.pullback (originalAffineFrameChart U)).map
            (A.identityPrincipalPartsProjection n))).hom := by
  obtain ⟨U, hx, t, ht, hI, η, hη, E, hE⟩ :=
    A.identity_divisor_local_principal_parts n x
  exact ⟨U, hx, originalAffineFrameCokernel_projection_surjective
    (A.unitToIdentityDivisor n) U η hη⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_principal_parts_affine_lift
