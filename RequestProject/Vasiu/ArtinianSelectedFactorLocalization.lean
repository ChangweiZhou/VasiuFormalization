import RequestProject.Vasiu.ArtinianSelectedIdempotent
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring

/-! The selected factor is the actual localization of the original Artinian
ring. Neither nilpotents nor the complementary factors are discarded. -/
noncomputable section
universe u v
namespace VasiuICM

private theorem selectedIdempotent_denominator_unit
    {Q : Type u} [CommRing Q] (q : MaximalSpectrum Q) (e : Q)
    (hq : Ideal.Quotient.mk q.asIdeal e = 1)
    (hp : ∀ p : MaximalSpectrum Q, p ≠ q → Ideal.Quotient.mk p.asIdeal e = 0)
    (s : Q) (hs : s ∉ q.asIdeal) : IsUnit (e * s + (1 - e)) := by
  classical
  by_contra hu
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal
    (Ideal.span {e * s + (1 - e)}) (fun h => hu (Ideal.span_singleton_eq_top.mp h))
  let p : MaximalSpectrum Q := ⟨I, hI⟩
  have hz : Ideal.Quotient.mk p.asIdeal (e * s + (1 - e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  by_cases h : p = q
  · rw [h] at hz
    have hz' : Ideal.Quotient.mk q.asIdeal s = 0 := by
      simpa only [map_add, map_mul, map_sub, map_one, hq, one_mul, sub_self,
        add_zero] using hz
    exact hs (Ideal.Quotient.eq_zero_iff_mem.mp hz')
  · have hz' : (1 : Q ⧸ p.asIdeal) = 0 := by
      simpa only [map_add, map_mul, map_sub, map_one, hp p h, zero_mul,
        sub_zero, zero_add] using hz
    exact one_ne_zero hz'

/-- A supported idempotent gives the actual prime localization, with no
assumed comparison of factors. Artinianity is used only for surjectivity. -/
theorem selectedIdempotent_isLocalizationAway
    {Q : Type u} [CommRing Q] [IsArtinianRing Q]
    (q : MaximalSpectrum Q) (L : Type v) [CommRing L] [Algebra Q L]
    [IsLocalization.AtPrime L q.asIdeal]
    (e : Q) (he : IsIdempotentElem e)
    (hq : Ideal.Quotient.mk q.asIdeal e = 1)
    (hp : ∀ p : MaximalSpectrum Q, p ≠ q → Ideal.Quotient.mk p.asIdeal e = 0) :
    IsLocalization.Away e L := by
  have heq : e ∉ q.asIdeal := by
    intro h
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [hq] at hz
    exact one_ne_zero hz
  apply IsLocalization.away_of_isIdempotentElem_of_mul he
  · intro x y
    constructor
    · intro h
      obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists q.asIdeal.primeCompl L).mp h
      let z : Q := e * (s : Q) + (1 - e)
      have hz : IsUnit z := selectedIdempotent_denominator_unit q e hq hp s s.property
      have hm (a : Q) : z * (e * a) = e * ((s : Q) * a) := by
        calc
          z * (e * a) = (e * e) * ((s : Q) * a) + (e - e * e) * a := by
            dsimp [z]; ring
          _ = e * ((s : Q) * a) := by rw [he]; ring
      apply hz.mul_left_cancel
      rw [hm, hm, hs]
    · intro h
      exact (IsLocalization.eq_iff_exists q.asIdeal.primeCompl L).mpr ⟨⟨e, heq⟩, h⟩
  · exact IsArtinianRing.localization_surjective q.asIdeal.primeCompl L

/-- Produce the selected idempotent and the canonical factor/localization
identification together. The displayed formula preserves the original map. -/
theorem artinian_exists_selected_factor_localization
    (Q : Type u) [CommRing Q] [IsArtinianRing Q]
    (q : MaximalSpectrum Q) (L : Type v) [CommRing L] [Algebra Q L]
    [IsLocalization.AtPrime L q.asIdeal] :
    ∃ e : Q, IsIdempotentElem e ∧
      Ideal.Quotient.mk q.asIdeal e = 1 ∧
      (∀ p : MaximalSpectrum Q, p ≠ q → Ideal.Quotient.mk p.asIdeal e = 0) ∧
      ∃ E : (Q ⧸ Ideal.span {1 - e}) ≃ₐ[Q] L,
        ∀ x : Q, E (Ideal.Quotient.mk _ x) = algebraMap Q L x := by
  obtain ⟨e, he, hq, hp⟩ := artinian_exists_selected_idempotent Q q
  letI : IsLocalization.Away e L := selectedIdempotent_isLocalizationAway q L e he hq hp
  letI : IsLocalization.Away e (Q ⧸ Ideal.span {1 - e}) :=
    IsLocalization.Away.quotient_of_isIdempotentElem he
  let E := IsLocalization.algEquiv (Submonoid.powers e) (Q ⧸ Ideal.span {1 - e}) L
  exact ⟨e, he, hq, hp, E, E.commutes⟩

end VasiuICM
#print axioms VasiuICM.selectedIdempotent_isLocalizationAway
#print axioms VasiuICM.artinian_exists_selected_factor_localization
