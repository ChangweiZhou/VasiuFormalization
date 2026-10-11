import RequestProject.Vasiu.IdentityDivisorExactSequence
import RequestProject.Vasiu.ModuleSectionConnectingObstruction

/-! # The original identity-divisor connecting obstruction

This is a constructed class in Ext¹ of the original unit module sheaf by
itself. Its vanishing is exactly global liftability through the original
positive-divisor projection. No cohomology dimension or vanishing premise
is supplied.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual Ext-valued additive principal-parts obstruction. -/
def identityPrincipalPartsDerivedObstruction (n : ℕ) :
    Γ(A.identityPrincipalPartsModule n, ⊤) →+
      Ext.{u + 1} (C := A.carrier.Modules) (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1 :=
  Scheme.Modules.sectionConnectingObstruction (A.identityDivisorShortComplex_shortExact n)

/-- The original global lifting problem is exactly the kernel of the genuine
connecting map of the original identity-divisor short exact sequence. -/
theorem identityPrincipalPartsDerivedObstruction_eq_zero_iff
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    A.identityPrincipalPartsDerivedObstruction n z = 0 ↔
      ∃ w : Γ(A.identityDivisorModule n, ⊤),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w = z :=
  Scheme.Modules.sectionConnectingObstruction_eq_zero_iff
    (A.identityDivisorShortComplex_shortExact n) z

end VasiuICM.AbelianSchemeCore

