import RequestProject.Reuse.AdicCompletionQuotientMaps
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.TopologicallyNilpotent

namespace VasiuICM
open Filter
open scoped Topology
variable {A B : Type*} [CommRing A] [CommRing B]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]

theorem adicRingMap_continuous (I : Ideal A) (J : Ideal B)
    (hI : IsAdic I) (hJ : IsAdic J) (f : A →+* B) (hf : I ≤ J.comap f) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [map_zero]
  apply (hI.hasBasis_nhds_zero.tendsto_iff hJ.hasBasis_nhds_zero).2
  intro n _
  exact ⟨n, trivial, fun a ha => idealPower_le_comap_of_le I J f hf n ha⟩

theorem adic_mem_topologicallyNilpotent (J : Ideal B) (hJ : IsAdic J)
    (y : B) (hy : y ∈ J) : IsTopologicallyNilpotent y := by
  apply hJ.hasBasis_nhds_zero.tendsto_right_iff.2
  intro n _
  filter_upwards [eventually_ge_atTop n] with m hm
  exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hy m)

end VasiuICM
