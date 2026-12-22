import RequestProject.Vasiu.AwayFinitePrimeProduct

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! At a supported original place, the finite prime product has exactly
its prescribed prime-power factor times a local unit. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (S : Finset (RationalAwayFromPPlaces p))
variable (n : RationalAwayFromPPlaces p → ℕ)

theorem rationalAwayFinitePrimeProduct_at_mem (v : RationalAwayFromPPlaces p) (hv : v ∈ S) :
    ∃ r : (v.val.adicCompletionIntegers ℚ)ˣ,
      (rationalAwayFinitePrimeProduct p S n : v.val.adicCompletionIntegers ℚ) =
        ((Rat.HeightOneSpectrum.primesEquiv v.val).val : v.val.adicCompletionIntegers ℚ)^n v *
          (r : v.val.adicCompletionIntegers ℚ) := by
  classical
  obtain ⟨r,hr⟩ := rationalAwayFinitePrimeProduct_isUnit p (S.erase v) n v (Finset.notMem_erase v S)
  refine ⟨r,?_⟩
  have hdNat : (Rat.HeightOneSpectrum.primesEquiv v.val).val ^ n v *
      rationalAwayFinitePrimeProduct p (S.erase v) n = rationalAwayFinitePrimeProduct p S n :=
    Finset.mul_prod_erase S (fun w => (Rat.HeightOneSpectrum.primesEquiv w.val).val ^ n w) hv
  have hdA := congrArg (fun a : ℕ => (a : v.val.adicCompletionIntegers ℚ)) hdNat
  simp only [Nat.cast_mul, Nat.cast_pow] at hdA
  rw [← hr] at hdA
  exact hdA.symm

end VasiuICM
#print axioms VasiuICM.rationalAwayFinitePrimeProduct_at_mem
