import RequestProject.Vasiu.IdentityDivisorMono
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # The actual identity-divisor short exact sequence of module sheaves

The quotient is the categorical cokernel of the original canonical map.
Its short exactness follows from the proved monicity, without any assertion
that taking sections preserves cokernels or produces global lifts.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual principal-parts module sheaf of the original identity divisor. -/
def identityPrincipalPartsModule (n : ℕ) : A.carrier.Modules :=
  cokernel (A.unitToIdentityDivisor n)

/-- The canonical map onto the actual sheaf cokernel. -/
def identityPrincipalPartsProjection (n : ℕ) :
    A.identityDivisorModule n ⟶ A.identityPrincipalPartsModule n :=
  cokernel.π (A.unitToIdentityDivisor n)

/-- The actual divisor complex O_A → O_A(n[e]) → P_n. -/
def identityDivisorShortComplex (n : ℕ) : ShortComplex A.carrier.Modules :=
  ShortComplex.mk (A.unitToIdentityDivisor n)
    (A.identityPrincipalPartsProjection n) (cokernel.condition _)

/-- On every base, a smooth relative curve has the genuine short exact
identity-divisor sequence in its original module-sheaf category. -/
theorem identityDivisorShortComplex_shortExact
    [SmoothOfRelativeDimension 1 A.hom] (n : ℕ) :
    (A.identityDivisorShortComplex n).ShortExact where
  exact := ShortComplex.exact_cokernel (A.unitToIdentityDivisor n)
  mono_f := A.unitToIdentityDivisor_mono n
  epi_g := inferInstanceAs (Epi (cokernel.π (A.unitToIdentityDivisor n)))

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsModule
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorShortComplex_shortExact
