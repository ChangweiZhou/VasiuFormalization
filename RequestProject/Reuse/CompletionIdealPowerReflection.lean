import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A)

/-- The literal completion map reflects every finite ideal-power membership through its nth evaluation. -/
theorem completion_map_mem_extended_pow_iff (n : ℕ) (x : A) :
    algebraMap A (AdicCompletion I A) x ∈
      (I.map (algebraMap A (AdicCompletion I A))) ^ n ↔ x ∈ I ^ n := by
  constructor
  · intro hx
    have hle : (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤
        RingHom.ker (AdicCompletion.evalₐ I n).toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change AdicCompletion.evalₐ I n (algebraMap A (AdicCompletion I A) r) = 0
      rw [AlgHom.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
    have hz := hle (by simpa only [Ideal.map_pow] using! hx)
    change AdicCompletion.evalₐ I n (algebraMap A (AdicCompletion I A) x) = 0 at hz
    rw [AlgHom.commutes] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  · intro hx
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx

/-- No Noetherianity, flatness, or completion injectivity premise is needed. -/
theorem completion_natCast_not_mem_extended_pow (p n : ℕ) (hp : (p : A) ∉ I ^ n) :
    (p : AdicCompletion I A) ∉ (I.map (algebraMap A (AdicCompletion I A))) ^ n := by
  simpa only [map_natCast] using! (completion_map_mem_extended_pow_iff A I n (p : A)).not.mpr hp
end VasiuICM
#print axioms VasiuICM.completion_map_mem_extended_pow_iff
#print axioms VasiuICM.completion_natCast_not_mem_extended_pow
