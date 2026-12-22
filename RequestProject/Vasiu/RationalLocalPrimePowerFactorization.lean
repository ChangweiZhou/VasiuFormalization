import RequestProject.Vasiu.RationalAwayPrimePowerKernel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual local completion integers factor as a unit times a power of
THE prime corresponding to the original place. -/
noncomputable section
open IsDedekindDomain
namespace VasiuICM

theorem rationalLocal_unit_mul_prime_pow (v : HeightOneSpectrum ℤ)
    (t : v.adicCompletionIntegers ℚ) (ht : t ≠ 0) :
    ∃ (n : ℕ) (u : (v.adicCompletionIntegers ℚ)ˣ),
      t = (u : v.adicCompletionIntegers ℚ) *
        ((Rat.HeightOneSpectrum.primesEquiv v).val : v.adicCompletionIntegers ℚ)^n := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  letI : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have ht' : e t ≠ 0 := by
    intro h
    apply ht
    apply e.injective
    simpa using! h
  refine ⟨(e t).valuation,
    Units.map e.symm.toRingEquiv.toRingHom.toMonoidHom (PadicInt.unitCoeff ht'), ?_⟩
  have h := congrArg e.symm (PadicInt.unitCoeff_spec ht')
  simpa only [map_mul, map_pow, map_natCast, e.symm_apply_apply] using! h

end VasiuICM
#print axioms VasiuICM.rationalLocal_unit_mul_prime_pow
