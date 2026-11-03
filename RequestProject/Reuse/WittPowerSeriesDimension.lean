import RequestProject.Reuse.PowerSeriesPrincipalMaximalIdeal
import RequestProject.Reuse.LocalTwoGeneratorDimension
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.PowerSeries.Ideal

namespace VasiuICM
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

theorem witt_powerSeries_dimension_le_two : ringKrullDim (PowerSeries (WittVector p k)) ≤ 2 := by
  have hr : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq
  exact localTwoGenerator_dimension_le_two (PowerSeries (WittVector p k))
    (PowerSeries.C (p : WittVector p k)) PowerSeries.X
    (powerSeries_maximalIdeal_span_pair (WittVector p k) p hr)

end VasiuICM
