import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Ideal.Operations

/-! Faithful flatness of an already flat algebra reflects from its actual
square-zero reduction, by the literal map on prime spectra. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C : Type u) [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)

include hI in
theorem squareZero_quotient_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
  intro p
  change p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  rw [range_comap_of_surjective (R := C) (C ⧸ I) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective]
  change RingHom.ker (Ideal.Quotient.mk I) ≤ p.asIdeal
  intro x hx
  have hxI : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hx2 : x*x = 0 := by
    apply Ideal.mem_bot.mp
    rw [← hI,pow_two]
    exact Ideal.mul_mem_mul hxI hxI
  exact (p.isPrime.mem_or_mem_of_mul_eq_zero hx2).elim id id

variable (S : Type u) [CommRing S] [Algebra C S] [Module.Flat C S]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

include hI in
theorem faithfullyFlat_of_squareZero_tensor_reduction
    [Module.FaithfullyFlat (C ⧸ I) ((C ⧸ I) ⊗[C] S)] :
    Module.FaithfullyFlat C S := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨pbar,hp⟩ := squareZero_quotient_comap_surjective C I hI p
  obtain ⟨q,hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := C ⧸ I) (B := (C ⧸ I) ⊗[C] S) pbar
  refine ⟨PrimeSpectrum.comap (algebraMap S ((C ⧸ I) ⊗[C] S)) q,?_⟩
  calc
    PrimeSpectrum.comap (algebraMap C S)
        (PrimeSpectrum.comap (algebraMap S ((C ⧸ I) ⊗[C] S)) q) =
        PrimeSpectrum.comap (algebraMap C ((C ⧸ I) ⊗[C] S)) q := by
      rw [← PrimeSpectrum.comap_comp_apply,← IsScalarTower.algebraMap_eq C S]
    _ = PrimeSpectrum.comap (Ideal.Quotient.mk I)
        (PrimeSpectrum.comap (algebraMap (C ⧸ I) ((C ⧸ I) ⊗[C] S)) q) := by
      rw [← PrimeSpectrum.comap_comp_apply]
      congr 1
    _ = p := by rw [hq,hp]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.squareZero_quotient_comap_surjective
#print axioms VasiuICM.EtaleDeformation.faithfullyFlat_of_squareZero_tensor_reduction
