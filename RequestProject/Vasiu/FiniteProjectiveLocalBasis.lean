import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Localization.Free
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
universe u
namespace VasiuICM

/-- Finite projective M with the GIVEN checked rank at p has an actual
Fin n basis on a principal neighborhood of p. No constant-rank claim is input. -/
theorem exists_localized_fin_basis_of_rankAtStalk
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M]
    (p : PrimeSpectrum R) (n : ℕ) (hn : Module.rankAtStalk M p = n) :
    ∃ r : R, r ∉ p.asIdeal ∧
      Nonempty (Module.Basis (Fin n) (Localization.Away r)
        (LocalizedModule (.powers r) M)) := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  letI : Module.Flat R M := inferInstance
  let Rp := Localization.AtPrime p.asIdeal
  let Mp := LocalizedModule p.asIdeal.primeCompl M
  letI : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
  let b : Module.Basis (Fin n) Rp Mp := Module.finBasisOfFinrankEq Rp Mp hn
  obtain ⟨r,hr,br,hbr⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) Rp b
  exact ⟨r,hr,⟨br⟩⟩

end VasiuICM

#print axioms VasiuICM.exists_localized_fin_basis_of_rankAtStalk
