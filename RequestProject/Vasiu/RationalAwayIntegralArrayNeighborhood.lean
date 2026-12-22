import RequestProject.Vasiu.RationalAwayIntegralPrincipalNeighborhood

/-! Uniform scalar principal neighborhoods for actual arrays of integral adeles.
Finite support is extracted from the native product topology. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter
open scoped Topology BigOperators
namespace VasiuICM

theorem rationalAwayIntegralArray_exists_principal_mul_subset
    (p : ℕ) (hp : p.Prime) {ι : Type*}
    (U : Set (ι → RationalAwayFromPIntegralProduct p))
    (hU : U ∈ 𝓝 (0 : ι → RationalAwayFromPIntegralProduct p)) :
    ∃ N : ℕ, N ≠ 0 ∧ Nat.Coprime N p ∧
      ∀ x : ι → RationalAwayFromPIntegralProduct p,
        (fun i => (N : RationalAwayFromPIntegralProduct p)*x i) ∈ U := by
  classical
  rw [nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨I,V,hV,hsub⟩ := hU
  choose n hn hc hmul using fun i => rationalAwayIntegral_exists_principal_mul_subset p hp (V i) (hV i)
  let N := ∏ i ∈ I, n i
  refine ⟨N,Finset.prod_ne_zero_iff.mpr (fun i hi => hn i),
    Nat.coprime_prod_left_iff.mpr (fun i hi => hc i),fun x => hsub ?_⟩
  intro i hi
  have hd : n i ∣ N := Finset.dvd_prod_of_mem n hi
  obtain ⟨c,hc⟩ := hd
  change (N : RationalAwayFromPIntegralProduct p)*x i ∈ V i
  rw [hc,Nat.cast_mul,mul_assoc]
  exact hmul i ((c : RationalAwayFromPIntegralProduct p)*x i)

end VasiuICM
#print axioms VasiuICM.rationalAwayIntegralArray_exists_principal_mul_subset
