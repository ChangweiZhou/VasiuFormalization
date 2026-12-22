import RequestProject.Vasiu.RationalAwayPlacePrimeCoprime
import Mathlib.NumberTheory.Padics.RingHoms

/-! Literal residue maps at an actual away-from-p rational prime and a prime
power, on the original integral product. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open IsDedekindDomain
namespace VasiuICM
local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

def rationalPrimePlace (q : Nat.Primes) : HeightOneSpectrum ℤ :=
  Rat.HeightOneSpectrum.primesEquiv.symm q

theorem rationalPrimePlace_asIdeal (q : Nat.Primes) :
    (rationalPrimePlace q).asIdeal = Ideal.span {(q.val : ℤ)} := by
  have he : (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ := by ext <;> simp
  have hs := Rat.HeightOneSpectrum.span_natGenerator (rationalPrimePlace q)
  change Ideal.span {((Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace q)).val : ℤ)} =
    (rationalPrimePlace q).asIdeal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom at hs
  have hq : Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace q) = q :=
    Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q
  rw [he,Ideal.map_id,hq] at hs
  exact hs.symm

def rationalAwayPrimePlace (p : ℕ) (hp : p.Prime) (q : Nat.Primes) (hq : q.val ≠ p) :
    RationalAwayFromPPlaces p := ⟨rationalPrimePlace q,by
  intro h
  have hmem : (q.val : ℤ) ∈ (rationalPrimePlace q).asIdeal := by
    rw [rationalPrimePlace_asIdeal]
    exact Ideal.subset_span (by simp)
  rw [h,Ideal.mem_span_singleton] at hmem
  have hd : p ∣ q.val := by exact_mod_cast hmem
  exact hq ((Nat.prime_dvd_prime_iff_eq hp q.property).mp hd).symm⟩

def rationalPrimeCompletionEquiv (q : Nat.Primes) :
    PadicInt q.val ≃+* (rationalPrimePlace q).adicCompletionIntegers ℚ := by
  letI : Algebra ℤ (((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm q).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (PadicInt.adicCompletionIntegersEquiv ℤ q).toRingEquiv

def rationalAwayIntegralPrimePowerResidue (p : ℕ) (hp : p.Prime)
    (q : Nat.Primes) (hq : q.val ≠ p) (k : ℕ) :
    RationalAwayFromPIntegralProduct p →+* ZMod (q.val^k) :=
  (PadicInt.toZModPow k).comp ((rationalPrimeCompletionEquiv q).symm.toRingHom.comp
    (Pi.evalRingHom (fun v : RationalAwayFromPPlaces p => v.val.adicCompletionIntegers ℚ)
      (rationalAwayPrimePlace p hp q hq)))


end VasiuICM
#print axioms VasiuICM.rationalPrimePlace_asIdeal
#print axioms VasiuICM.rationalAwayIntegralPrimePowerResidue
