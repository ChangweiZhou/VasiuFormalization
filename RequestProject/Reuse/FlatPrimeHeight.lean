import RequestProject.Reuse.PrimeHeightCompat
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.AlgebraicGeometry.StructureSheaf

/-! Going-down gives the direction complementary to integral contraction:
height at the base is at most height upstairs. No Noetherian hypothesis. -/
noncomputable section
namespace VasiuICM.FlatPrimeHeight
variable {R S : Type*} [CommRing R] [CommRing S]

theorem comap_height_le (f : R →+* S) (hf : f.Flat) (p : PrimeSpectrum S) :
    (PrimeSpectrum.comap f p).asIdeal.height ≤ p.asIdeal.height := by
  letI : Algebra R S := f.toAlgebra
  letI : Module.Flat R S := hf
  rw [Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  change Order.height (PrimeSpectrum.comap f p) ≤ Order.height p
  apply Order.height_le_iff'.mpr
  intro l hl
  letI : p.asIdeal.LiesOver l.last.asIdeal := ⟨by
    rw [hl]
    rfl⟩
  obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l p.asIdeal
  rw [← hlen]
  simpa only [hlast] using! (Order.length_le_height_last (p := L))

theorem affineStalk_ringKrullDim_le (f : R →+* S) (hf : f.Flat)
    (p : PrimeSpectrum S) :
    ringKrullDim ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk
      (PrimeSpectrum.comap f p)) ≤
    ringKrullDim ((AlgebraicGeometry.Spec.structureSheaf S).presheaf.stalk p) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (PrimeSpectrum.comap f p).asIdeal,
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal]
  exact WithBot.coe_le_coe.mpr (comap_height_le f hf p)
end VasiuICM.FlatPrimeHeight
#print axioms VasiuICM.FlatPrimeHeight.comap_height_le
#print axioms VasiuICM.FlatPrimeHeight.affineStalk_ringKrullDim_le
