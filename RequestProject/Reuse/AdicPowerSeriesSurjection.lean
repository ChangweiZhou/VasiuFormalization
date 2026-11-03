import RequestProject.Reuse.PowerSeriesPrincipalMaximalIdeal
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import RequestProject.Reuse.AdicPowerSeriesEvaluation
import Mathlib.RingTheory.AdicCompletion.Functoriality

noncomputable section
namespace VasiuICM
open IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
variable [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
variable (r : A) (hr : maximalIdeal A = Ideal.span {r})
variable (f : A →+* B) (y : B) (hm : maximalIdeal B = Ideal.span {f r, y})
variable (hf : Ideal.span {r} ≤ (maximalIdeal B).comap f) (hy : y ∈ maximalIdeal B)

include hr hm in
theorem adicPowerSeriesEval_map_maximalIdeal :
    (maximalIdeal (PowerSeries A)).map
      (adicPowerSeriesEval (Ideal.span {r}) (maximalIdeal B) f hf y hy) = maximalIdeal B := by
  rw [powerSeries_maximalIdeal_span_pair A r hr, Ideal.map_span, Set.image_pair,
    adicPowerSeriesEval_C, adicPowerSeriesEval_X]
  exact hm.symm

include hr hm in
theorem adicPowerSeriesEval_surjective
    (hs : Function.Surjective ((residue B).comp f)) :
    Function.Surjective (adicPowerSeriesEval (Ideal.span {r}) (maximalIdeal B) f hf y hy) := by
  let e := adicPowerSeriesEval (Ideal.span {r}) (maximalIdeal B) f hf y hy
  let J := maximalIdeal (PowerSeries A)
  have hJ : J.map e = maximalIdeal B := adicPowerSeriesEval_map_maximalIdeal r hr f y hm hf hy
  letI : IsAdicComplete J (PowerSeries A) :=
    MvPowerSeries.isAdicComplete_maximalIdeal (σ := Unit) (R := A)
  letI : IsHausdorff (J.map e) B := by
    rw [hJ]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := J) e
  intro z
  let eqv : B ⧸ J.map e ≃+* ResidueField B := Ideal.quotEquivOfEq hJ
  obtain ⟨a, ha⟩ := hs (eqv z)
  refine ⟨PowerSeries.C a, eqv.injective ?_⟩
  change eqv (Ideal.Quotient.mk (J.map e) (e _)) = eqv z
  have hread (b : B) : eqv (Ideal.Quotient.mk (J.map e) b) = residue B b :=
    Ideal.quotEquivOfEq_mk hJ b
  rw [hread]
  change residue B (adicPowerSeriesEval (Ideal.span {r}) (maximalIdeal B) f hf y hy (PowerSeries.C a)) = eqv z
  rw [adicPowerSeriesEval_C]
  exact ha

end VasiuICM
