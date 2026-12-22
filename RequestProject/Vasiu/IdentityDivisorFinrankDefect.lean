import RequestProject.Vasiu.IdentityDivisorDerivedKernelQuotient
import RequestProject.Vasiu.IdentityDivisorFiniteSections
import RequestProject.Vasiu.LinearExactFinrankDefect
import Mathlib.Algebra.Field.IsField

/-! # Numerical defect of actual positive-divisor sections over a field open

The deficit is the dimension of the image of the genuine derived connecting
map. The theorem does not assume or determine the dimension of the full H1.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

/-- Actual structural functions embed through the canonical divisor section. -/
theorem identityDivisorBaseConstants_injective (n : ℕ) (V : S.Opens) :
    Function.Injective (A.identityDivisorBaseConstants n V) := by
  intro b c h
  apply (A.app_bijective_of_reduced_locallyNoetherian_base V).1
  apply A.unitToIdentityDivisor_app_injective n (A.hom ⁻¹ᵁ V)
  exact h

/-- The original positive-section dimension plus its actual obstruction-image
 dimension is n+1 on an affine open whose original coefficient ring is a field. -/
theorem identityDivisor_finrank_defect_of_basis (n : ℕ) (V : S.affineOpens)
    (hK : IsField Γ(S, V.1))
    (b : Module.Basis (Fin n) Γ(S, V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1)) :
    finrank Γ(S, V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V.1) +
      finrank Γ(S, V.1) (A.identityPrincipalPartsBaseDerivedLinear n V.1).range = n + 1 := by
  letI := hK.toField
  letI := Module.Finite.of_basis b
  letI := A.identityDivisor_finite_sections_of_principalParts n V
  have h := LinearMap.finrank_defect_of_exact
    (A.identityDivisorBaseConstants n V.1)
    (A.identityPrincipalPartsBaseProjection n V.1)
    (A.identityPrincipalPartsBaseDerivedLinear n V.1)
    (A.identityDivisorBaseConstants_injective n V.1)
    (A.identityDivisorBaseSectionComplex_exact n V.1)
    (A.identityPrincipalPartsBaseProjection_range n V.1)
  simpa only [Module.finrank_eq_card_basis b, Fintype.card_fin] using! h

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseConstants_injective
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_finrank_defect_of_basis
