import RequestProject.Vasiu.CoefficientSpecSchematicDominance
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The actual coefficient inclusion hits every minimal prime, and its image
contains a generization of every base point. Neither full surjectivity nor
flatness of this coefficient inclusion is assumed or asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- Every minimal prime of the actual coefficient subalgebra is hit by the
original coefficient inclusion on spectra. -/
theorem coefficientSpec_minimalPrime_lift
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) (p : PrimeSpectrum E)
    (hp : p.asIdeal ∈ minimalPrimes E) :
    ∃ q : Spec (.of R),
      (Spec.map (CommRingCat.ofHom (algebraMap E R))) q = p := by
  obtain ⟨q, hq, he⟩ :=
    Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
      (f := algebraMap E R) Subtype.val_injective p.asIdeal hp
  refine ⟨⟨q, hq⟩, ?_⟩
  change PrimeSpectrum.comap (algebraMap E R) ⟨q, hq⟩ = p
  exact PrimeSpectrum.ext he

/-- Every point of the actual coefficient base has a generization that is
literally the image of a point of the original base. This does not say the
point itself is in that image. -/
theorem coefficientSpec_exists_specializing_image
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) (s : Spec (.of E)) :
    ∃ q : Spec (.of R),
      (Spec.map (CommRingCat.ofHom (algebraMap E R))) q ⤳ s := by
  obtain ⟨p, hp, hps⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal E))
    (J := s.asIdeal) bot_le
  obtain ⟨q, hq⟩ := coefficientSpec_minimalPrime_lift E ⟨p, hp.1.1⟩ hp
  refine ⟨q, ?_⟩
  rw [hq]
  exact (PrimeSpectrum.le_iff_specializes ⟨p, hp.1.1⟩ s).mp hps

end VasiuICM
#print axioms VasiuICM.coefficientSpec_minimalPrime_lift
#print axioms VasiuICM.coefficientSpec_exists_specializing_image
