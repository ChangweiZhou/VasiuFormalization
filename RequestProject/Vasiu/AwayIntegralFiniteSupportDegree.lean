import RequestProject.Vasiu.AwayFinitePrimeProductLocalFactor

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! A nonzero integral local family which is literally one almost
everywhere is a single positive prime-to-p integer times local units.
The integer is produced from the original finite exceptional places. -/
noncomputable section
open scoped BigOperators
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (t : ∀ v : RationalAwayFromPPlaces p, v.val.adicCompletionIntegers ℚ)
variable (ht : ∀ v, t v ≠ 0) (h1 : ∀ᶠ v in Filter.cofinite, t v=1)

include ht h1 hp in
theorem awayIntegralFiniteSupport_degree :
    ∃ d : ℕ, 0<d ∧ Nat.Coprime d p ∧
      ∀ v : RationalAwayFromPPlaces p,
        ∃ w : (v.val.adicCompletionIntegers ℚ)ˣ,
          t v = (w : v.val.adicCompletionIntegers ℚ) * (d : v.val.adicCompletionIntegers ℚ) := by
  classical
  have hfin : {v : RationalAwayFromPPlaces p | t v ≠ 1}.Finite := Filter.eventually_cofinite.mp h1
  let S := hfin.toFinset
  have hfac : ∀ v : RationalAwayFromPPlaces p,
      ∃ (n : ℕ) (u : (v.val.adicCompletionIntegers ℚ)ˣ),
        t v = (u : v.val.adicCompletionIntegers ℚ) *
          ((Rat.HeightOneSpectrum.primesEquiv v.val).val : v.val.adicCompletionIntegers ℚ)^n :=
    fun v => rationalLocal_unit_mul_prime_pow v.val (t v) (ht v)
  choose n u hu using hfac
  let d := rationalAwayFinitePrimeProduct p S n
  refine ⟨d,rationalAwayFinitePrimeProduct_pos p S n,
    rationalAwayFinitePrimeProduct_coprime p hp S n,?_⟩
  intro v
  by_cases hv : v ∈ S
  · obtain ⟨r,hr⟩ := rationalAwayFinitePrimeProduct_at_mem p S n v hv
    refine ⟨u v * r⁻¹,?_⟩
    change t v = (↑(u v * r⁻¹) : v.val.adicCompletionIntegers ℚ) *
      (rationalAwayFinitePrimeProduct p S n : v.val.adicCompletionIntegers ℚ)
    rw [hu v, hr]
    rw [Units.val_mul, mul_mul_mul_comm, Units.inv_mul, mul_one]
  · have htv : t v=1 := by
      by_contra hn
      exact hv (by simpa only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using! hn)
    obtain ⟨r,hr⟩ := rationalAwayFinitePrimeProduct_isUnit p S n v hv
    refine ⟨r⁻¹,?_⟩
    change t v = (↑r⁻¹ : v.val.adicCompletionIntegers ℚ) *
      (rationalAwayFinitePrimeProduct p S n : v.val.adicCompletionIntegers ℚ)
    rw [htv, ← hr]
    simp

end VasiuICM
#print axioms VasiuICM.awayIntegralFiniteSupport_degree
