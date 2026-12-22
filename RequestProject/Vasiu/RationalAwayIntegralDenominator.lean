import RequestProject.Vasiu.RationalAwayPrimePowerResidue

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! All original away-place integrality determines the denominator once
its excluded-prime factor has been ruled out. -/
noncomputable section
namespace VasiuICM

theorem rationalAway_integral_den_eq_one (p : ℕ) (hp : p.Prime)
    (r : ℚ) (hden : Nat.Coprime r.den p)
    (hint : ∀ v : RationalAwayFromPPlaces p,
      algebraMap ℚ (v.val.adicCompletion ℚ) r ∈ v.val.adicCompletionIntegers ℚ) :
    r.den = 1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro q hq hqd
  by_cases hqp : q = p
  · subst q
    have hpd : p ∣ Nat.gcd r.den p := Nat.dvd_gcd hqd (dvd_refl p)
    rw [hden.gcd_eq_one] at hpd
    exact hp.ne_one (Nat.dvd_one.mp hpd)
  · let v : RationalAwayFromPPlaces p := rationalAwayPrimePlace p hp ⟨q,hq⟩ hqp
    have hv := hint v
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at hv
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion] at hv
    simp only [Function.comp_apply, Algebra.algebraMap_self_apply] at hv
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hv
    have hn : (r.den : ℤ) ∉ (rationalPrimePlace ⟨q,hq⟩).asIdeal :=
      Rat.valuation_le_one_iff_den.mp hv
    apply hn
    rw [rationalPrimePlace_asIdeal, Ideal.mem_span_singleton]
    exact_mod_cast hqd

end VasiuICM
#print axioms VasiuICM.rationalAway_integral_den_eq_one
