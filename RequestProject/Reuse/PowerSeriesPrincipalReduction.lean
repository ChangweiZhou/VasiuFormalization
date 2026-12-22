import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
open MvPowerSeries
variable (σ : Type*) (R K : Type*) [CommRing R] [CommRing K]
variable (f : R →+* K)

/-- Coefficientwise lifting proves surjectivity on the literal power-series rings. -/
theorem powerSeriesMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (MvPowerSeries.map (σ := σ) f) := by
  classical
  intro a
  choose b hb using (fun n : σ →₀ ℕ => hf (coeff n a))
  refine ⟨b, ?_⟩
  ext n
  exact hb n

/-- A principal coefficient kernel remains principal, with its literal constant generator. -/
theorem powerSeriesMap_ker (r : R) (hker : RingHom.ker f = Ideal.span {r}) :
    RingHom.ker (MvPowerSeries.map (σ := σ) f) = Ideal.span {C r} := by
  classical
  ext a
  constructor
  · intro ha
    have hc (n : σ →₀ ℕ) : coeff n a ∈ Ideal.span {r} := by
      rw [← hker]
      have h := congrArg (coeff n) ha
      simpa only [coeff_map, map_zero] using! h
    have hd (n : σ →₀ ℕ) : r ∣ coeff n a := Ideal.mem_span_singleton.mp (hc n)
    choose b hb using hd
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b, ?_⟩
    ext n
    simpa only [coeff_C_mul] using! hb n
  · intro ha
    have hr : f r = 0 := by
      apply (show r ∈ RingHom.ker f from ?_)
      rw [hker]
      exact Ideal.subset_span (Set.mem_singleton r)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    change MvPowerSeries.map f a = 0
    rw [hb, map_mul, map_C, hr, map_zero, zero_mul]

def powerSeriesPrincipalReductionEquiv (hf : Function.Surjective f)
    (r : R) (hker : RingHom.ker f = Ideal.span {r}) :
    (MvPowerSeries σ R ⧸ Ideal.span {C r}) ≃+* MvPowerSeries σ K :=
  (Ideal.quotEquivOfEq (powerSeriesMap_ker σ R K f r hker).symm).trans
    (RingHom.quotientKerEquivOfSurjective (powerSeriesMap_surjective σ R K f hf))

theorem powerSeriesPrincipalReductionEquiv_mk (hf : Function.Surjective f)
    (r : R) (hker : RingHom.ker f = Ideal.span {r}) (a : MvPowerSeries σ R) :
    powerSeriesPrincipalReductionEquiv σ R K f hf r hker (Ideal.Quotient.mk _ a) =
      MvPowerSeries.map f a := rfl
end VasiuICM
#print axioms VasiuICM.powerSeriesMap_surjective
#print axioms VasiuICM.powerSeriesMap_ker
#print axioms VasiuICM.powerSeriesPrincipalReductionEquiv
#print axioms VasiuICM.powerSeriesPrincipalReductionEquiv_mk
