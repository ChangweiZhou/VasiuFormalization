import RequestProject.Reuse.FinTwoSeriesReadbacks
import RequestProject.Reuse.WittIteratedLinearQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "A" => PowerSeries W
local notation "S" => MvPowerSeries (Fin 2) W
local notation "T" => PowerSeries A
local instance finTwoOuterCoefficientAlgebra : Algebra A T := MvPowerSeries.instAlgebra

theorem finTwoLinearRelation_map :
    (finTwoSeriesEquiv : S ≃+* T) ((p : S) - MvPowerSeries.X 0) =
      -((Polynomial.X - Polynomial.C (p : A) : Polynomial A) : T) := by
  rw [map_sub, map_natCast, finTwoSeriesEquiv_X_zero, powerSeriesLinearQuotient_relation]
  simp only [map_natCast]
  ring

theorem finTwoLinearIdeal_map :
    Ideal.span {((Polynomial.X - Polynomial.C (p : A) : Polynomial A) : T)} =
      (Ideal.span {((p : S) - MvPowerSeries.X 0)}).map
        (finTwoSeriesEquiv : S ≃+* T).toRingHom := by
  rw [Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {(finTwoSeriesEquiv : S ≃+* T) ((p : S) - MvPowerSeries.X 0)}
  rw [finTwoLinearRelation_map, Ideal.span_singleton_neg]

end VasiuICM
