import RequestProject.Crystalline.AbelianPDivisibleGroup
import RequestProject.Crystalline.MessingDieudonneCrystal

/-!
# P3B-F feasibility boundary

This is the Lean counterpart of `docs/P3B_F_FEASIBILITY_PROBE.md`.  It records
the prerequisites visible before a Faltings integral-comparison theorem can be
used.  It intentionally carries no comparison map, equivalence, or conclusion:
those belong to a later narrowly source-indexed standard import.
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace VasiuICM

namespace P3B

/-! The degree range occurring in the feasibility probe. -/

def comparisonDegreeBound (p i : ℕ) : Prop := i ≤ 2 * (p - 2)

/-! The actual prerequisite inventory for the comparison probe. -/

structure FaltingsIntegralComparisonPrerequisites (R : CommRingCat.{u}) where
  /-- The actual positive-dimensional candidate is still an input here. -/
  abelianScheme : AbelianSchemeCore (Spec R)
  /-- The residue characteristic parameter. -/
  p : ℕ
  p_prime : p.Prime
  /-- The actual multiplication-by-`p` isogeny input. -/
  isogeny : abelianScheme.IsogenyTheorem p
  /-- The remaining Messing existence input, indexed by the actual scheme. -/
  messingCarrierExists :
    Va3.Dieudonne.Messing.AbelianSchemeMessingCarrierExistsStatement
      abelianScheme

namespace FaltingsIntegralComparisonPrerequisites

variable {R : CommRingCat.{u}}

theorem torsionFiniteFlat_is_derived
    (D : FaltingsIntegralComparisonPrerequisites R) :
    AbelianSchemeTorsionFiniteFlatTheorem D.abelianScheme D.p :=
  D.abelianScheme.torsionFiniteFlat_of_isogeny D.isogeny

theorem degree_bound_is_explicit
    (D : FaltingsIntegralComparisonPrerequisites R) (i : ℕ)
    (hi : comparisonDegreeBound D.p i) :
    i ≤ 2 * (D.p - 2) :=
  hi

end FaltingsIntegralComparisonPrerequisites

end P3B

end VasiuICM
