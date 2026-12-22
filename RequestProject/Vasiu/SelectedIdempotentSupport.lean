import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Idempotents

/-! Support at one maximal factor is detected by ACTUAL localizations.
This statement retains nilpotents and makes no reducedness assumption. -/
noncomputable section
universe u
namespace VasiuICM

theorem selectedIdempotent_support
    (Q : Type u) [CommRing Q] (q : MaximalSpectrum Q) (e c : Q)
    (he : IsIdempotentElem e) (hq : Ideal.Quotient.mk q.asIdeal e = 1)
    (hc : ∀ p : MaximalSpectrum Q, p ≠ q →
      algebraMap Q (Localization.AtPrime p.asIdeal) c = 0) : c = e * c := by
  have hcomp : (1-e)*c = 0 := by
    apply eq_zero_of_localization
    intro J hJ
    letI : J.IsMaximal := hJ
    by_cases h : J = q.asIdeal
    · subst J
      have henot : e ∉ q.asIdeal := by
        intro hmem
        have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [hq] at hz
        exact one_ne_zero hz
      let f := algebraMap Q (Localization.AtPrime q.asIdeal)
      have hu : IsUnit (f e) :=
        IsLocalization.map_units (Localization.AtPrime q.asIdeal) (⟨e,henot⟩ : q.asIdeal.primeCompl)
      have he' : f e * f e = f e := by
        simpa only [map_mul] using! congrArg f he
      have h1 : f e = 1 := hu.mul_left_cancel (by simpa only [mul_one] using! he')
      change f ((1-e)*c) = 0
      rw [map_mul, map_sub, map_one, h1, sub_self, zero_mul]
    · have hz := hc ⟨J,hJ⟩ (fun hp => h (congrArg MaximalSpectrum.asIdeal hp))
      rw [map_mul, hz, mul_zero]
  simpa only [sub_mul, one_mul, sub_eq_zero] using! hcomp

end VasiuICM
#print axioms VasiuICM.selectedIdempotent_support
