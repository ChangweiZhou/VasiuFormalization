import RequestProject.Vasiu.ModuleOpenRestrictionScalar
import RequestProject.Vasiu.ModuleSectionConnectingLinear
import RequestProject.Vasiu.IdentityPrincipalPartsOpenDerivedObstruction

/-! # Actual scalar compatibility of the derived obstruction on original opens

The scalar map is the actual top-open isomorphism of the original open
subscheme. On a whole base preimage the formula uses the actual structural
pullback of a base function.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The same constructed open obstruction respects its original coefficient ring. -/
theorem identityPrincipalPartsOpenDerivedObstruction_smul
    (n : ℕ) (U : A.carrier.Opens) (r : Γ(A.carrier, U))
    (z : Γ(A.identityPrincipalPartsModule n, U)) :
    A.identityPrincipalPartsOpenDerivedObstruction n U (r • z) =
      U.topIso.inv r • A.identityPrincipalPartsOpenDerivedObstruction n U z := by
  change Scheme.Modules.sectionConnectingLinear
      (A.identityDivisorOpenShortComplex_shortExact n U)
      (Scheme.Modules.openRestrictionTopEquiv (A.identityPrincipalPartsModule n) U (r • z)) =
    U.topIso.inv r • Scheme.Modules.sectionConnectingLinear
      (A.identityDivisorOpenShortComplex_shortExact n U)
      (Scheme.Modules.openRestrictionTopEquiv (A.identityPrincipalPartsModule n) U z)
  rw [Scheme.Modules.openRestrictionTopEquiv_smul, _root_.map_smul]

/-- On the whole preimage, the formula retains the actual structural pullback. -/
theorem identityPrincipalPartsOpenDerivedObstruction_base_smul
    (n : ℕ) (V : S.Opens) (r : Γ(S, V))
    (z : Γ(A.identityPrincipalPartsModule n, A.hom ⁻¹ᵁ V)) :
    A.identityPrincipalPartsOpenDerivedObstruction n (A.hom ⁻¹ᵁ V)
        (A.hom.app V r • z) =
      (A.hom ⁻¹ᵁ V).topIso.inv (A.hom.app V r) •
        A.identityPrincipalPartsOpenDerivedObstruction n (A.hom ⁻¹ᵁ V) z :=
  A.identityPrincipalPartsOpenDerivedObstruction_smul n (A.hom ⁻¹ᵁ V) (A.hom.app V r) z

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsOpenDerivedObstruction_smul
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsOpenDerivedObstruction_base_smul
