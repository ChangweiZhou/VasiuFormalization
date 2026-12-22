import RequestProject.Reuse.PowerSeriesPrincipalMaximalIdeal
import RequestProject.Reuse.LocalTwoGeneratorDimension
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.PowerSeries.Ideal

namespace VasiuICM
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

-- Mathlib v4.31: elaborating Witt vector power series instances is slower
set_option maxHeartbeats 1000000 in
theorem witt_powerSeries_dimension_le_two : ringKrullDim (PowerSeries (WittVector p k)) ≤ 2 := by
  have hr : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq
  have hm := powerSeries_maximalIdeal_span_pair (WittVector p k) p hr
  -- Mathlib v4.31: route the Noetherian instance through the DVR structure explicitly.
  haveI hW : IsNoetherianRing (WittVector p k) :=
    @PrincipalIdealRing.isNoetherianRing _ _
      (WittVector.isDiscreteValuationRing (p := p) (k := k)).toIsPrincipalIdealRing
  haveI hN : IsNoetherianRing (PowerSeries (WittVector p k)) := inferInstance
  haveI hL : IsLocalRing (PowerSeries (WittVector p k)) := inferInstance
  exact @localTwoGenerator_dimension_le_two (PowerSeries (WittVector p k)) _ hL hN
    (PowerSeries.C (p : WittVector p k)) PowerSeries.X hm

end VasiuICM
