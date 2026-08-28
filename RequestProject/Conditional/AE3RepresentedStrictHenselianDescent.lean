import RequestProject.Conditional.AE3RepresentedIntegralH0Closure
import RequestProject.Conditional.AE3GlobalAmalgamation
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Represented input to strict-henselian descent

The legacy `StrictHenselianDescentBoundary` asks independently for an integral
ambient over `R0`, a closure in it, a generic ambient comparison, and equality
with the source generic ideal.  On the finite-free represented path all four
are constructions: they are the integral contraction of the actual `H0'`
inside represented `GL(M0)`.

This adapter leaves only the genuinely later descent inputs: comparison of the
constructed integral closure after base change with the constructed global
group over `R`, and the standard faithfully-flat reductivity descent theorem.
-/

namespace VasiuICM

universe u

open scoped PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group

namespace CorrectedAE3Global

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable [IsDomain R₀] [IsNoetherianRing R₀] [Module.Flat O R₀]
variable (D : FiniteAffineAmalgamDiagram)
variable [Algebra O D.R] [Algebra R₀ D.R] [IsScalarTower O R₀ D.R]
variable [IsLocalRing D.R] [Module.FaithfullyFlat O D.R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (X : AffineGroupHopf D.R)
variable (IsReductiveR : AffineGroupHopf D.R → Prop)

include D in
omit [Module.Flat O R₀] [IsNoetherianRing R₀] [IsLocalRing D.R] in
/-- Flatness of `O → R0` is not an additional source hypothesis: over the DVR
`O`, injectivity of `O → R0` makes `R0` torsion-free and hence flat.  The
injectivity is derived from the faithfully-flat composite `O → D.R`. -/
theorem flat_O_R0_of_O_R_faithfullyFlat : Module.Flat O R₀ := by
  letI : Module.IsTorsionFree O R₀ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap_O_R0_injective_of_O_R_faithfullyFlat O R₀ D.R)
  infer_instance

/-- Build the final strict-henselian boundary with its integral geometric
objects and generic identity filled by the represented contraction.

No ambient, closed subgroup, generic equivalence, or generic-ideal equality is
an argument.  `globalComparison` and `reductiveDescent` are precisely the two
remaining descent theorems. -/
noncomputable def representedStrictHenselianDescentBoundary
    (hclosure : AE3RepresentedIntegralH0Closure.HasHopfClosure
      O π hπ R₀ M₀ G)
    (globalComparison :
      ((AE3RepresentedIntegralH0Closure.closedSubgroup
        O π hπ R₀ M₀ G hclosure).toAffineGroup.baseChange D.R).Coord
          ≃ₐc[D.R] X.Coord)
    (IsReductive0 : AffineGroupHopf R₀ → Prop)
    (reductiveDescent :
      Module.FaithfullyFlat R₀ D.R →
      HenselianLocalRing D.R →
      IsSepClosed (IsLocalRing.ResidueField D.R) →
      IsReductiveR X →
      IsReductive0
        (AE3RepresentedIntegralH0Closure.closedSubgroup
          O π hπ R₀ M₀ G hclosure).toAffineGroup) :
    StrictHenselianDescentBoundary D O π R₀ M₀ G.toSourceData X IsReductiveR where
  ambient0Integral :=
    AE3RepresentedIntegralH0Closure.integralAmbient0 O π R₀ M₀ G
  closure0 :=
    AE3RepresentedIntegralH0Closure.closedSubgroup O π hπ R₀ M₀ G hclosure
  genericAmbientEquiv :=
    AE3RepresentedIntegralH0Closure.ambientGenericEquiv O π R₀ M₀ G
  genericIdeal_eq :=
    AE3RepresentedIntegralH0Closure.closedSubgroup_genericIdeal_eq
      O π hπ R₀ M₀ G hclosure
  globalComparison := globalComparison
  IsReductive0 := IsReductive0
  reductive_of_faithfullyFlat_strictHenselian := reductiveDescent

end CorrectedAE3Global

end VasiuICM
