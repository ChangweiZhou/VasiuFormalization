import Mathlib
import RequestProject.Conditional.CompletedBaseChange
import RequestProject.Conditional.CompletedAdjacentAlternative

/-!
# Excellence and normal local factors of the completed base change

These interfaces isolate only standard commutative algebra used in the reconstruction
of the completed local argument in `GST_src/ST.tex`.  They contain no action,
invariant-ring equality, selected section, factor transitivity, quadratic data,
parity, or étaleness conclusion.
-/

namespace VasiuICM.Conditional

/-- **Standard excellence input (§3).**  Under the usual noetherian excellence
hypotheses, the completion of a finite normal semilocal algebra is finite and
normal (a finite product of normal complete local rings).  This package records
only the three consequences needed for the actual completed tensor algebra.
The geometric adapter must prove these fields from the precise excellence and
completion hypotheses; normality is not asserted for arbitrary tensor products. -/
structure ExcellentCompletedBaseChangePackage
    (R₀ R C : Type*) [CommRing R₀] [CommRing R] [CommRing C]
    [Algebra R₀ R] [Algebra R₀ C] where
  /-- Excellence preserves normality for this completed finite normal algebra. -/
  completedNormal : IsIntegrallyClosed (CompletedBaseChange R₀ R C)
  /-- The completed base embeds faithfully in the completed algebra. -/
  completedFaithful : FaithfulSMul R (CompletedBaseChange R₀ R C)
  /-- Completion/base change preserves module-finiteness here. -/
  completedFinite : Module.Finite R (CompletedBaseChange R₀ R C)

variable {R C : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing C] [Algebra R C]
  (P : HenselianFiniteAlgebraDecomposition R C)

/-- **Standard normal-factor input (§8).**  A local factor of a finite product
which is normal is an integrally closed domain.  This narrow package is the
standard retract/product inheritance statement; it carries no group action or
étaleness information. -/
structure NormalLocalFactorPackage where
  /-- Every local factor is normal. -/
  factorNormal : ∀ j, letI := P.factor_commRing j; IsIntegrallyClosed (P.Factor j)
  /-- Every nonzero local normal factor is a domain. -/
  factorDomain : ∀ j, letI := P.factor_commRing j; IsDomain (P.Factor j)

/-- **Selected-factor finiteness (§8).** -/
theorem selectedFactor_finite {V : Type*} [CommRing V] [Algebra R V] [IsLocalRing V]
    (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    Module.Finite R (SelectedCompletedFactor (P := P) sec) := by
  exact P.factor_finite _

/-- **Selected-factor locality (§8).** -/
theorem selectedFactor_local {V : Type*} [CommRing V] [Algebra R V] [IsLocalRing V]
    (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    IsLocalRing (SelectedCompletedFactor (P := P) sec) := by
  exact P.factor_local _

/-- **Selected-factor normality (§8).** -/
theorem selectedFactor_normal (N : NormalLocalFactorPackage P)
    {V : Type*} [CommRing V] [Algebra R V] [IsLocalRing V] (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    IsIntegrallyClosed (SelectedCompletedFactor (P := P) sec) := by
  exact N.factorNormal _

/-- **Selected-factor domainhood (§8).** -/
theorem selectedFactor_domain (N : NormalLocalFactorPackage P)
    {V : Type*} [CommRing V] [Algebra R V] [IsLocalRing V] (sec : C →ₐ[R] V) :
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    IsDomain (SelectedCompletedFactor (P := P) sec) := by
  exact N.factorDomain _

/- Faithfulness of one factor does not follow from faithfulness of an arbitrary
product: different factors can have different kernels over the base.  Downstream
it is derived from faithfulness of `C` together with transitivity of the actual
factor action, which forces all factor kernels to agree. -/

end VasiuICM.Conditional
