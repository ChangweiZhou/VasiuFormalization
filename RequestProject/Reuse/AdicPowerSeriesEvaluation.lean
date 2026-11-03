import RequestProject.Reuse.AdicRingMapContinuity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.PowerSeries.Evaluation

noncomputable section
namespace VasiuICM
variable {A B : Type*} [CommRing A] [CommRing B]
variable (I : Ideal A) (J : Ideal B) [IsAdicComplete J B]
variable (f : A →+* B) (hf : I ≤ J.comap f) (y : B) (hy : y ∈ J)

def adicPowerSeriesEval : PowerSeries A →+* B := by
  letI : WithIdeal A := ⟨I⟩
  letI : WithIdeal B := ⟨J⟩
  have hI : IsAdic I := rfl
  have hJ : IsAdic J := rfl
  letI : IsLinearTopology B B := IsLinearTopology.mk_of_hasBasis B hJ.hasBasis_nhds_zero
  have hc := hJ.isAdicComplete_iff.mp (inferInstance : IsAdicComplete J B)
  letI : CompleteSpace B := hc.1
  letI : T2Space B := hc.2
  exact PowerSeries.eval₂Hom (adicRingMap_continuous I J hI hJ f hf)
    (adic_mem_topologicallyNilpotent J hJ y hy)

theorem adicPowerSeriesEval_C (a : A) :
    adicPowerSeriesEval I J f hf y hy (PowerSeries.C a) = f a := by
  letI : WithIdeal A := ⟨I⟩
  letI : WithIdeal B := ⟨J⟩
  simp only [adicPowerSeriesEval, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

theorem adicPowerSeriesEval_X :
    adicPowerSeriesEval I J f hf y hy PowerSeries.X = y := by
  letI : WithIdeal A := ⟨I⟩
  letI : WithIdeal B := ⟨J⟩
  simp only [adicPowerSeriesEval, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

theorem adicPowerSeriesEval_polynomial (P : Polynomial A) :
    adicPowerSeriesEval I J f hf y hy (P : PowerSeries A) = P.eval₂ f y := by
  letI : WithIdeal A := ⟨I⟩
  letI : WithIdeal B := ⟨J⟩
  simp only [adicPowerSeriesEval, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_coe]

end VasiuICM
