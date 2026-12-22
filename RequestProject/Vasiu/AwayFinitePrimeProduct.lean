import RequestProject.Vasiu.RationalLocalPrimePowerFactorization
import RequestProject.Vasiu.RationalAwayPlacePrimeCoprime

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Finite prime-power products over the ORIGINAL away places are
positive, prime to p, and local units at every place outside their support. -/
noncomputable section
open scoped BigOperators
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (S : Finset (RationalAwayFromPPlaces p)) (n : RationalAwayFromPPlaces p → ℕ)

def rationalAwayFinitePrimeProduct : ℕ :=
  ∏ v ∈ S, (Rat.HeightOneSpectrum.primesEquiv v.val).val ^ n v

theorem rationalAwayFinitePrimeProduct_pos : 0 < rationalAwayFinitePrimeProduct p S n := by
  apply Finset.prod_pos
  intro v hv
  exact pow_pos (Rat.HeightOneSpectrum.primesEquiv v.val).property.pos _

include hp in
theorem rationalAwayFinitePrimeProduct_coprime :
    Nat.Coprime (rationalAwayFinitePrimeProduct p S n) p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro v hv
  exact (rationalAwayPlace_prime_coprime p hp v).pow_left _

theorem rationalAwayFinitePrimeProduct_isUnit (v : RationalAwayFromPPlaces p) (hv : v ∉ S) :
    IsUnit (rationalAwayFinitePrimeProduct p S n : v.val.adicCompletionIntegers ℚ) := by
  classical
  simp only [rationalAwayFinitePrimeProduct, Nat.cast_prod, Nat.cast_pow]
  apply IsUnit.prod_iff.mpr
  intro w hw
  apply IsUnit.pow
  apply rationalLocal_prime_isUnit
  intro heq
  have hvw : v.val=w.val := heq.trans (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply w.val)
  have he : v=w := Subtype.ext hvw
  exact hv (he ▸ hw)

end VasiuICM
#print axioms VasiuICM.rationalAwayFinitePrimeProduct_pos
#print axioms VasiuICM.rationalAwayFinitePrimeProduct_coprime
#print axioms VasiuICM.rationalAwayFinitePrimeProduct_isUnit
