import RequestProject.Vasiu.RationalAwayIntegralPadicEval
import RequestProject.Vasiu.PadicResidueCompositeKernel

/-! Exact prime-power divisibility in the original away integral product.
No adelic group identification or matrix surjectivity is asserted. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open IsDedekindDomain
namespace VasiuICM
local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

theorem rationalLocal_prime_isUnit (q : Nat.Primes) (v : HeightOneSpectrum ℤ)
    (hv : v ≠ rationalPrimePlace q) : IsUnit (q.val : v.adicCompletionIntegers ℚ) := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  have hq : (Rat.HeightOneSpectrum.primesEquiv v).val ≠ q.val := by
    intro h
    apply hv
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact (Subtype.ext h).trans (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q).symm
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hu : IsUnit (e (q.val : v.adicCompletionIntegers ℚ)) := by
    rw [map_natCast, PadicInt.isUnit_iff]
    rw [PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Rat.HeightOneSpectrum.primesEquiv v).property q.property).mpr hq
  have h := hu.map e.symm.toRingEquiv.toRingHom
  change IsUnit (e.symm (e (q.val : v.adicCompletionIntegers ℚ))) at h
  rw [e.symm_apply_apply] at h
  exact h

theorem rationalAwayIntegralPrimePowerResidue_zero_dvd (p : ℕ) (hp : p.Prime)
    (q : Nat.Primes) (hq : q.val ≠ p) (k : ℕ)
    (x : RationalAwayFromPIntegralProduct p)
    (hx : rationalAwayIntegralPrimePowerResidue p hp q hq k x = 0) :
    (q.val : RationalAwayFromPIntegralProduct p)^k ∣ x := by
  classical
  have hl : ∀ v : RationalAwayFromPPlaces p,
      (q.val : v.val.adicCompletionIntegers ℚ)^k ∣ x v := by
    intro v
    by_cases hv : v = rationalAwayPrimePlace p hp q hq
    · subst v
      rw [rationalAwayIntegralPrimePowerResidue_apply_eval] at hx
      exact padicResidue_comp_zero_dvd (rationalPrimeCompletionEquiv q).symm
        (Pi.evalRingHom (fun v : RationalAwayFromPPlaces p => v.val.adicCompletionIntegers ℚ)
          (rationalAwayPrimePlace p hp q hq)) k x hx
    · have hv' : v.val ≠ rationalPrimePlace q := fun h => hv (Subtype.ext h)
      exact ((rationalLocal_prime_isUnit q v.val hv').pow k).dvd
  choose y hy using hl
  exact ⟨y,funext hy⟩

end VasiuICM
#print axioms VasiuICM.rationalLocal_prime_isUnit
#print axioms VasiuICM.rationalAwayIntegralPrimePowerResidue_zero_dvd
