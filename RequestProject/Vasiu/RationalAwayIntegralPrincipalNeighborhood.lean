import RequestProject.Vasiu.RationalLocalIntegralPrincipalNeighborhood
import RequestProject.Vasiu.RationalAwayPlacePrimeCoprime
import Mathlib.Data.Nat.GCD.BigOperators

/-! Native finite-support product neighborhoods contain a prime-to-p principal
integral ideal. This uses the actual away-from-p integral product, not an
assumed congruence neighborhood basis. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter IsDedekindDomain
open scoped Topology BigOperators
namespace VasiuICM

theorem rationalAwayIntegral_exists_principal_mul_subset (p : ℕ) (hp : p.Prime)
    (U : Set (RationalAwayFromPIntegralProduct p))
    (hU : U ∈ 𝓝 (0 : RationalAwayFromPIntegralProduct p)) :
    ∃ N : ℕ, N ≠ 0 ∧ Nat.Coprime N p ∧
      ∀ x : RationalAwayFromPIntegralProduct p, (N : RationalAwayFromPIntegralProduct p)*x ∈ U := by
  classical
  rw [nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨I,V,hV,hsub⟩ := hU
  choose k hk using fun v : RationalAwayFromPPlaces p =>
    rationalLocalIntegral_exists_power_mul_subset v.val (V v) (hV v)
  let q : RationalAwayFromPPlaces p → ℕ := fun v =>
    (Rat.HeightOneSpectrum.primesEquiv v.val).val
  let N := ∏ v ∈ I, q v ^ k v
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv =>
    pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv v.val).property.ne_zero
  have hcop : Nat.Coprime N p := Nat.coprime_prod_left_iff.mpr fun v hv =>
    (rationalAwayPlace_prime_coprime p hp v).pow_left _
  refine ⟨N,hN,hcop,fun x => hsub ?_⟩
  intro v hv
  have hd : q v ^ k v ∣ N := Finset.dvd_prod_of_mem (fun v => q v ^ k v) hv
  obtain ⟨c,hc⟩ := hd
  have hx := hk v ((c : v.val.adicCompletionIntegers ℚ) * x v)
  change (N : v.val.adicCompletionIntegers ℚ) * x v ∈ V v
  rw [hc,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  exact hx

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegral_exists_principal_mul_subset
