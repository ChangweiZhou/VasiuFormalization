import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import RequestProject.Conditional.HodgeCompletedLocalRing

/-!
# Smoothness of an original local algebra from its completion

This file isolates the completed-local criterion used after Proposition
`prop:completed-local` of `Vasiu_integral_models_streamlined.tex`.  The
conclusion concerns the original essentially finite-type local algebra, not
ordinary algebraic formal smoothness of either completed ring.
-/

universe uO uA uR uS

namespace VasiuICM

/-- **Essential finite-type hypothesis at the point in Proposition
`prop:completed-local`.**

This project-local name records that the original local algebra is essentially
of finite type over the base; it is exactly Mathlib's
`Algebra.EssFiniteType`. -/
abbrev EssentiallyFiniteTypeLocalAlgebra
    (O : Type uO) (A : Type uA) [CommRing O] [CommRing A] [Algebra O A] : Prop :=
  Algebra.EssFiniteType O A

/-- **Completion datum for the original local ring in Proposition
`prop:completed-local`.**

Pinned Mathlib provides the concrete `AdicCompletion` construction but no
predicate saying that an arbitrary algebra is *the* completion of a local
ring.  This narrow predicate fills that gap: as an `A`-algebra, `R` is
isomorphic to the maximal-ideal adic completion of `A`. -/
def IsCompletedLocalRingOf
    (A : Type uA) (R : Type uR)
    [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R] : Prop :=
  Nonempty (R ≃ₐ[A] AdicCompletion (IsLocalRing.maximalIdeal A) A)

/-- **Power-series target in equation (6.4), Proposition
`prop:completed-local`.**

The completed target is a formal power-series algebra in finitely many
variables over the base.  No instance of ordinary
`Algebra.FormallySmooth O S` is asserted. -/
def PowerSeriesLocalPresentation
    (O : Type uO) (S : Type uS)
    [CommRing O] [CommRing S] [Algebra O S] : Prop :=
  ∃ n : ℕ, Nonempty (S ≃ₐ[O] MvPowerSeries (Fin n) O)

/-- **Standard completed-local smoothness criterion used after Proposition
`prop:completed-local`.**

For an original Noetherian local algebra essentially of finite type over `O`,
if its maximal-ideal completion is identified with a finite-variable formal
power-series algebra over `O`, then the original local algebra is formally
smooth over `O`.  This is the narrow external EGA/Cohen criterion missing from
pinned Mathlib.  It says nothing about ordinary formal smoothness of either
completion. -/
structure CompletedLocalSmoothnessCriterionPackage : Prop where
  formallySmooth_of_completion_powerSeries :
    ∀ {O : Type uO} {A : Type uA} {R : Type uR} {S : Type uS}
      [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
      [CommRing A] [CommRing R] [CommRing S]
      [Algebra O A] [Algebra O R] [Algebra O S]
      [IsLocalRing A] [IsLocalHom (algebraMap O A)] [IsNoetherianRing A]
      [Algebra A R] [IsScalarTower O A R],
      EssentiallyFiniteTypeLocalAlgebra O A →
      IsCompletedLocalRingOf A R →
      PowerSeriesLocalPresentation O S →
      (R ≃ₐ[O] S) →
      Algebra.FormallySmooth O A

/-- **Combined original-local and completed-local data for Proposition
`prop:completed-local`.**

It links the original essentially finite-type local algebra `A` to its
completion `R`, and records that the target `S` is a finite-variable
power-series algebra.  The completed equivalence is deliberately derived, not
stored. -/
structure HodgeLocalSmoothnessPresentation
    (O : Type uO) (A : Type uA) (R : Type uR) (S : Type uS)
    [CommRing O] [CommRing A] [CommRing R] [CommRing S]
    [Algebra O A] [Algebra O R] [Algebra O S] where
  completedPresentation : HodgeCompletedLocalPresentation O R S
  baseDomain : IsDomain O
  baseDVR : IsDiscreteValuationRing O
  baseComplete : IsAdicComplete (IsLocalRing.maximalIdeal O) O
  originalLocal : IsLocalRing A
  structuralMapLocal : IsLocalHom (algebraMap O A)
  originalNoetherian : IsNoetherianRing A
  essentiallyFiniteType : EssentiallyFiniteTypeLocalAlgebra O A
  completionAlgebra : Algebra A R
  scalarTower : IsScalarTower O A R
  completionData : @IsCompletedLocalRingOf A R _ originalLocal _ completionAlgebra
  powerSeriesTarget : PowerSeriesLocalPresentation O S

namespace HodgeLocalSmoothnessPresentation

variable {O : Type uO} {A : Type uA} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing A] [CommRing R] [CommRing S]
variable [Algebra O A] [Algebra O R] [Algebra O S]

/-- **Source-faithful smoothness conclusion of Proposition
`prop:completed-local`.**

First derive the genuine equivalence of completed local rings from corrected
Cohen/Nakayama and equal dimension.  Then apply the isolated completed-local
criterion to the original finite-type local algebra. -/
theorem formallySmooth
    (D : HodgeLocalSmoothnessPresentation O A R S)
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (SmoothCriterion : CompletedLocalSmoothnessCriterionPackage.{uO, uA, uR, uS}) :
    Algebra.FormallySmooth O A := by
  letI := D.baseDomain
  letI := D.baseDVR
  letI := D.baseComplete
  letI := D.originalLocal
  letI := D.structuralMapLocal
  letI := D.originalNoetherian
  letI := D.completionAlgebra
  letI := D.scalarTower
  exact SmoothCriterion.formallySmooth_of_completion_powerSeries
    D.essentiallyFiniteType D.completionData D.powerSeriesTarget
    (D.completedPresentation.completedLocalEquiv Cohen)

end HodgeLocalSmoothnessPresentation

end VasiuICM
