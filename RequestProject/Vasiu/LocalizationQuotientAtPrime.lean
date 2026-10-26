import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Basic

/-! The actual quotient of a localization is the localization of the actual
quotient. The induced prime and every comparison map are constructed. -/
noncomputable section
universe u v
namespace VasiuICM

 theorem quotient_isLocalization
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I : Ideal R) :
    letI : Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    IsLocalization (M.map (Ideal.Quotient.mk I)) (S ⧸ I.map (algebraMap R S)) := by
  letI : Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  apply IsLocalization.of_surjective M S
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (I.map (algebraMap R S))) Ideal.Quotient.mk_surjective
  · rfl
  · simp only [Ideal.mk_ker]
    exact le_rfl

 theorem quotient_primeCompl_map
    {R : Type u} [CommRing R] (q I : Ideal R) [q.IsPrime] (hI : I ≤ q) :
    letI : (q.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hI
    q.primeCompl.map (Ideal.Quotient.mk I) = (q.map (Ideal.Quotient.mk I)).primeCompl := by
  letI : (q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hI
  have hc : (q.map (Ideal.Quotient.mk I)).primeCompl.comap (Ideal.Quotient.mk I) =
      q.primeCompl := by
    ext r
    change Ideal.Quotient.mk I r ∉ q.map (Ideal.Quotient.mk I) ↔ r ∉ q
    change r ∉ (q.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) ↔ r ∉ q
    rw [Ideal.comap_map_mk hI]
  rw [← hc]
  exact Submonoid.map_comap_eq_of_surjective (f := Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective _

 theorem exists_localizationQuotientAtPrimeEquiv
    (R : Type u) [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
    (q I : Ideal R) [q.IsPrime] [IsLocalization.AtPrime S q] (hI : I ≤ q) :
    letI : (q.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hI
    ∃ e : Localization.AtPrime (q.map (Ideal.Quotient.mk I)) ≃+*
        (S ⧸ I.map (algebraMap R S)),
      ∀ r : R, e (algebraMap (R ⧸ I) (Localization.AtPrime (q.map (Ideal.Quotient.mk I)))
        (Ideal.Quotient.mk I r)) = Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) := by
  letI : (q.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hI
  letI : Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  letI : IsLocalization (q.map (Ideal.Quotient.mk I)).primeCompl
      (S ⧸ I.map (algebraMap R S)) := by
    rw [← quotient_primeCompl_map q I hI]
    exact quotient_isLocalization R S q.primeCompl I
  let e := IsLocalization.algEquiv (q.map (Ideal.Quotient.mk I)).primeCompl
    (Localization.AtPrime (q.map (Ideal.Quotient.mk I)))
    (S ⧸ I.map (algebraMap R S))
  refine ⟨e.toRingEquiv,?_⟩
  intro r
  exact e.commutes (Ideal.Quotient.mk I r)
end VasiuICM
#print axioms VasiuICM.quotient_isLocalization
#print axioms VasiuICM.exists_localizationQuotientAtPrimeEquiv
