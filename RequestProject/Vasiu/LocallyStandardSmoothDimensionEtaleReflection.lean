import RequestProject.Vasiu.StandardSmoothDimensionEtaleReflection
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Ideal.Prime

/-! A genuine source prime chooses a nontrivial standard-smooth principal
source chart from the unit-ideal cover. Hence locally standard relative
dimension reflects through an étale map onto a standard-smooth target chart.
The target standard-smooth premise remains explicit; target smoothness is
not asserted by this algebraic chart lemma. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
variable (R B A : Type) [CommRing R] [CommRing B] [CommRing A]
variable [Nontrivial B]
variable [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]

theorem standardSmooth_relativeDimension_of_locally_formallyEtale (d : ℕ)
    [Algebra.IsStandardSmooth R B] [Algebra.FormallyEtale B A]
    (x : PrimeSpectrum A)
    (hlocal : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap R A)) :
    Algebra.IsStandardSmoothOfRelativeDimension d R B := by
  obtain ⟨s, hs, hstd⟩ := hlocal
  have hex : ∃ t ∈ s, t ∉ x.asIdeal := by
    by_contra! h
    have hle : Ideal.span s ≤ x.asIdeal := Ideal.span_le.mpr h
    rw [hs] at hle
    exact x.isPrime.ne_top (top_unique hle)
  obtain ⟨t, hts, htx⟩ := hex
  have hzero : (0 : A) ∉ Submonoid.powers t := by
    intro hz
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff 0 t).mp hz
    apply htx
    apply x.isPrime.mem_of_pow_mem k
    rw [hk]
    exact x.asIdeal.zero_mem
  letI : Nontrivial (Localization.Away t) :=
    (IsLocalization.toLocalizationMap (Submonoid.powers t) (Localization.Away t)).nontrivial hzero
  letI : Algebra.FormallyEtale B (Localization.Away t) :=
    Algebra.FormallyEtale.comp B A (Localization.Away t)
  letI : Algebra.IsStandardSmoothOfRelativeDimension d R (Localization.Away t) := by
    have hh := hstd t hts
    rw [← IsScalarTower.algebraMap_eq R A (Localization.Away t)] at hh
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mp hh
  exact standardSmooth_relativeDimension_of_formallyEtale R B (Localization.Away t) d

#print axioms standardSmooth_relativeDimension_of_locally_formallyEtale
end VasiuICM
