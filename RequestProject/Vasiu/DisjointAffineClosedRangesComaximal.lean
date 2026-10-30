import RequestProject.Concrete.AffineFiniteGroupQuotient
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Actual disjoint affine closed ranges imply comaximal defining kernels.
Surjective ring maps ensure these are the entire closed loci, including
nonreduced rings; no field-point-only replacement is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace VasiuICM

theorem comaximal_kernels_of_disjoint_prime_ranges
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : R →+* T)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hd : Disjoint (Set.range (PrimeSpectrum.comap f))
      (Set.range (PrimeSpectrum.comap g))) :
    IsCoprime (RingHom.ker f) (RingHom.ker g) := by
  rw [range_comap_of_surjective _ f hf,
    range_comap_of_surjective _ g hg] at hd
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  rw [PrimeSpectrum.zeroLocus_sup]
  exact Set.disjoint_iff_inter_eq_empty.mp hd

theorem comaximal_kernels_of_disjoint_Spec_ranges
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : R →+* T)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hd : Disjoint
      (Set.range (Spec.map (CommRingCat.ofHom f)))
      (Set.range (Spec.map (CommRingCat.ofHom g)))) :
    IsCoprime (RingHom.ker f) (RingHom.ker g) := by
  apply comaximal_kernels_of_disjoint_prime_ranges f g hf hg
  exact hd

end VasiuICM
#print axioms VasiuICM.comaximal_kernels_of_disjoint_prime_ranges
#print axioms VasiuICM.comaximal_kernels_of_disjoint_Spec_ranges
