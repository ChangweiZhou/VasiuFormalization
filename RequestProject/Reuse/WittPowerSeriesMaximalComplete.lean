import RequestProject.Reuse.NYLLPowerSeriesComplete
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Complete

namespace VasiuICM
open IsLocalRing
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

theorem witt_maximalIdeal_complete :
    IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
  have hm : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq
  exact Eq.mpr (congrArg (fun I : Ideal (WittVector p k) =>
    IsAdicComplete I (WittVector p k)) hm)
    (inferInstance : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k))

theorem witt_powerSeries_maximalIdeal_complete :
    IsAdicComplete (maximalIdeal (PowerSeries (WittVector p k)))
      (PowerSeries (WittVector p k)) := by
  letI := witt_maximalIdeal_complete p k
  exact MvPowerSeries.isAdicComplete_maximalIdeal (σ := Unit) (R := WittVector p k)

end VasiuICM
