import RequestProject.Vasiu.IdentityPrincipalPartsBaseDerivedLinear
import RequestProject.Vasiu.IdentityDivisorBaseSectionComplex
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Original positive-divisor sections modulo structural functions

The actual section quotient is linearly identified with the kernel of the
constructed derived obstruction. The forward map is the literal original
principal-parts projection on the same whole base preimage.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

-- Isolate the elementary quotient construction from the concrete sheaf carriers.
private def exactSectionQuotientKernel
    {R M N P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : R →ₗ[R] M) (g : M →ₗ[R] N) (d : N →ₗ[R] P)
    (hfg : Function.Exact f g) (hgd : g.range = d.ker) :
    (M ⧸ f.range) ≃ₗ[R] d.ker :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp hfg).symm).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hgd))

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual principal parts that lift are exactly the kernel of the actual derived map. -/
theorem identityPrincipalPartsBaseProjection_range (n : ℕ) (V : S.Opens) :
    (A.identityPrincipalPartsBaseProjection n V).range =
      (A.identityPrincipalPartsBaseDerivedLinear n V).ker := by
  ext z
  exact (A.identityPrincipalPartsBaseDerivedLinear_eq_zero_iff n V z).symm

variable [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

/-- The quotient is by actual structural base functions, not by a supplied kernel. -/
def identityDivisorDerivedKernelQuotient (n : ℕ) (V : S.Opens) :=
  exactSectionQuotientKernel
    (A.identityDivisorBaseConstants n V)
    (A.identityPrincipalPartsBaseProjection n V)
    (A.identityPrincipalPartsBaseDerivedLinear n V)
    (A.identityDivisorBaseSectionComplex_exact n V)
    (A.identityPrincipalPartsBaseProjection_range n V)

/-- The comparison sends an actual section class to its actual original principal part. -/
theorem identityDivisorDerivedKernelQuotient_mk (n : ℕ) (V : S.Opens)
    (w : Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V)) :
    (A.identityDivisorDerivedKernelQuotient n V (Submodule.Quotient.mk w) :
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V)) =
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (A.hom ⁻¹ᵁ V) w := rfl

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorDerivedKernelQuotient
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorDerivedKernelQuotient_mk
