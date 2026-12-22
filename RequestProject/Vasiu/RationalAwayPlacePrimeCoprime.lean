import RequestProject.Vasiu.StandardModularAwayFromPIntegralSet
import Mathlib.Data.Nat.Prime.Basic

/-! Actual excluded height-one prime gives the expected prime-to-p scalar. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open IsDedekindDomain
namespace VasiuICM

theorem rationalAwayPlace_prime_ne (p : ℕ) (v : RationalAwayFromPPlaces p) :
    (Rat.HeightOneSpectrum.primesEquiv v.val).val ≠ p := by
  intro h
  have he : (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ := by
    ext <;> simp
  have hs := Rat.HeightOneSpectrum.span_natGenerator v.val
  change Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v.val).val : ℤ)} =
    v.val.asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom at hs
  rw [he,Ideal.map_id,h] at hs
  exact v.property hs.symm

theorem rationalAwayPlace_prime_coprime (p : ℕ) (hp : p.Prime)
    (v : RationalAwayFromPPlaces p) :
    Nat.Coprime (Rat.HeightOneSpectrum.primesEquiv v.val).val p :=
  (Nat.coprime_primes (Rat.HeightOneSpectrum.primesEquiv v.val).property hp).mpr
    (rationalAwayPlace_prime_ne p v)

end VasiuICM
#print axioms VasiuICM.rationalAwayPlace_prime_ne
#print axioms VasiuICM.rationalAwayPlace_prime_coprime
