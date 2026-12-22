import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # A principal affine neighbourhood of an entire augmented section

A surjective augmentation identifies its spectrum with the zero locus of
its kernel. Every open containing that whole closed subset therefore
contains a principal open whose defining element augments to exactly one.
This is a generic affine lemma; it assumes no Weierstrass geometry.

Source-only: this new module has not yet been compiler-checked.
-/

namespace VasiuICM.WeierstrassCubic

universe u v

/-- An open containing the whole section of a surjective augmentation
contains a principal open defined by an element with augmentation one. -/
theorem exists_augmentation_eq_one_basicOpen_subset
    {B : Type u} {A : Type v} [CommRing B] [CommRing A]
    (ε : B →+* A) (hε : Function.Surjective ε)
    (U : TopologicalSpace.Opens (PrimeSpectrum B))
    (hU : Set.range (PrimeSpectrum.comap ε) ⊆ (U : Set (PrimeSpectrum B))) :
    ∃ s : B, ε s = 1 ∧ PrimeSpectrum.basicOpen s ≤ U := by
  obtain ⟨J, hJ⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
      ((U : Set (PrimeSpectrum B))ᶜ)).mp U.isOpen.isClosed_compl
  have hsum : J ⊔ RingHom.ker ε = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    rw [PrimeSpectrum.zeroLocus_sup, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxU : x ∈ U := hU (by
      rw [range_comap_of_surjective A ε hε]
      exact hx.2)
    have hxUc : x ∈ (U : Set (PrimeSpectrum B))ᶜ := by
      rw [hJ]
      exact hx.1
    exact hxUc hxU
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hsum
  obtain ⟨s, hsJ, k, hk, hsk⟩ := hsum
  refine ⟨s, ?_, ?_⟩
  · have hk0 : ε k = 0 := hk
    have h := congrArg ε hsk
    simpa only [map_add, hk0, add_zero, map_one] using! h
  · intro x hx
    by_contra hxU
    have hxJ : x ∈ PrimeSpectrum.zeroLocus (J : Set B) := by
      rw [← hJ]
      exact hxU
    exact (PrimeSpectrum.mem_basicOpen s x).mp hx
      ((PrimeSpectrum.mem_zeroLocus x (J : Set B)).mp hxJ hsJ)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.exists_augmentation_eq_one_basicOpen_subset
