import RequestProject.Vasiu.SchemeIdempotentsClosedThickening
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The literal coefficient map between two positive ideal-power quotients. -/
abbrev idealPowerCoefficientMap {m n : ℕ} (h : m ≤ n) :
    A ⧸ I ^ (n+1) →+* A ⧸ I ^ (m+1) :=
  Ideal.Quotient.factorPow I (Nat.add_le_add_right h 1)

theorem idealPowerCoefficientMap_kernel_nilpotent {m n : ℕ} (h : m ≤ n)
    (z : A ⧸ I ^ (n+1)) (hz : z ∈ RingHom.ker (idealPowerCoefficientMap I h)) :
    z ^ (n+1) = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  have ha : a ∈ I ^ (m+1) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [RingHom.mem_ker, idealPowerCoefficientMap,
      Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk] using hz
  have haI : a ∈ I := Ideal.pow_le_self (Nat.succ_ne_zero m) ha
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow haI (n+1))

def idealPowerCoefficientInclusion {m n : ℕ} (h : m ≤ n) :
    Spec (.of (A ⧸ I ^ (m+1))) ⟶ Spec (.of (A ⧸ I ^ (n+1))) :=
  Spec.map (CommRingCat.ofHom (idealPowerCoefficientMap I h))

instance idealPowerCoefficientInclusion_isClosedImmersion {m n : ℕ} (h : m ≤ n) :
    IsClosedImmersion (idealPowerCoefficientInclusion I h) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)))

instance idealPowerCoefficientInclusion_surjective {m n : ℕ} (h : m ≤ n) :
    Surjective (idealPowerCoefficientInclusion I h) := by
  constructor
  apply (PrimeSpectrum.isHomeomorph_comap (idealPowerCoefficientMap I h) ?_ ?_).surjective
  · intro z
    refine ⟨1, Nat.zero_lt_one, ?_⟩
    rw [pow_one]
    exact Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) z
  · intro z hz
    exact mem_nilradical.mpr ⟨n+1, idealPowerCoefficientMap_kernel_nilpotent I h z hz⟩

end VasiuICM
#print axioms VasiuICM.idealPowerCoefficientInclusion_surjective
