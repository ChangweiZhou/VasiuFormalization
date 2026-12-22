import RequestProject.Vasiu.ArtinianSelectedFactorLocalization
import RequestProject.Vasiu.LocalizationQuotientAtPrime

/-! A finite-jet quotient of a whole ring and its selected local factor.
The comparison retains both quotient maps and the actual localization map. -/
noncomputable section
universe u v
namespace VasiuICM

theorem artinian_exists_selected_localizationQuotient_factor
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (q : MaximalSpectrum R) (I : Ideal R) [IsLocalization.AtPrime S q.asIdeal]
    (hI : I ≤ q.asIdeal) [IsArtinianRing (R ⧸ I)] :
    ∃ e : R ⧸ I, IsIdempotentElem e ∧
      Ideal.Quotient.mk (q.asIdeal.map (Ideal.Quotient.mk I)) e = 1 ∧
      (∀ p : MaximalSpectrum (R ⧸ I),
        p.asIdeal ≠ q.asIdeal.map (Ideal.Quotient.mk I) →
        Ideal.Quotient.mk p.asIdeal e = 0) ∧
      ∃ E : ((R ⧸ I) ⧸ Ideal.span {1 - e}) ≃+* (S ⧸ I.map (algebraMap R S)),
        ∀ r : R, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk I r)) =
          Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) := by
  letI : (q.asIdeal.map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa only [Ideal.mk_ker] using! hI)
  let q' : MaximalSpectrum (R ⧸ I) :=
    ⟨q.asIdeal.map (Ideal.Quotient.mk I), inferInstance⟩
  obtain ⟨e, he, hq, hp, E, hE⟩ := artinian_exists_selected_factor_localization
    (R ⧸ I) q' (Localization.AtPrime q'.asIdeal)
  obtain ⟨F, hF⟩ := exists_localizationQuotientAtPrimeEquiv R S q.asIdeal I hI
  refine ⟨e, he, hq, ?_, E.toRingEquiv.trans F, ?_⟩
  · intro p hne
    apply hp p
    intro h
    apply hne
    exact congrArg MaximalSpectrum.asIdeal h
  · intro r
    change F (E (Ideal.Quotient.mk _ (Ideal.Quotient.mk I r))) = _
    rw [hE]
    exact hF r

end VasiuICM
#print axioms VasiuICM.artinian_exists_selected_localizationQuotient_factor
