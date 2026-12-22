import RequestProject.Vasiu.RationalLocalPrimePowerFactorization

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Nonzero elements of the actual local field are units of its integer
ring times an integer power of the actual corresponding rational prime. -/
noncomputable section
open IsDedekindDomain
namespace VasiuICM

theorem rationalLocal_field_unit_mul_prime_zpow (v : HeightOneSpectrum ℤ)
    (x : v.adicCompletion ℚ) (hx : x ≠ 0) :
    ∃ (z : ℤ) (u : (v.adicCompletionIntegers ℚ)ˣ),
      x = ((u : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) *
        ((Rat.HeightOneSpectrum.primesEquiv v).val : v.adicCompletion ℚ)^z := by
  let A := v.adicCompletionIntegers ℚ
  rcases A.mem_or_inv_mem x with hmem | hinv
  · have ht : (⟨x,hmem⟩ : A) ≠ 0 := by intro h; apply hx; exact congrArg Subtype.val h
    obtain ⟨n,u,hu⟩ := rationalLocal_unit_mul_prime_pow v ⟨x,hmem⟩ ht
    refine ⟨(n : ℤ),u,?_⟩
    have hh := congrArg (fun a : A => (a : v.adicCompletion ℚ)) hu
    simpa using! hh
  · have ht : (⟨x⁻¹,hinv⟩ : A) ≠ 0 := by
      intro h
      exact inv_ne_zero hx (congrArg Subtype.val h)
    obtain ⟨n,u,hu⟩ := rationalLocal_unit_mul_prime_pow v ⟨x⁻¹,hinv⟩ ht
    refine ⟨-(n : ℤ),u⁻¹,?_⟩
    have hh := congrArg (fun a : A => (a : v.adicCompletion ℚ)) hu
    have huinv : (((u⁻¹ : Aˣ) : A) : v.adicCompletion ℚ) =
        (((u : A) : v.adicCompletion ℚ))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact_mod_cast u.inv_val
    have h := congrArg Inv.inv hh
    simpa [huinv, mul_comm, mul_inv_rev] using! h

end VasiuICM
#print axioms VasiuICM.rationalLocal_field_unit_mul_prime_zpow
