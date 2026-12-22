import RequestProject.Vasiu.PadicIntegralPrincipalNeighborhood

/-! The same uniform principal-neighborhood producer on the ACTUAL height-one
completion-integer carrier used by the rational finite adeles. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter IsDedekindDomain
open scoped Topology
namespace VasiuICM

-- Mathlib v4.31: adic completion ring instance search is slower
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem rationalLocalIntegral_exists_power_mul_subset
    (v : HeightOneSpectrum ℤ) (U : Set (v.adicCompletionIntegers ℚ))
    (hU : U ∈ 𝓝 (0 : v.adicCompletionIntegers ℚ)) :
    ∃ k : ℕ, ∀ x : v.adicCompletionIntegers ℚ,
      ((Rat.HeightOneSpectrum.primesEquiv v).val : v.adicCompletionIntegers ℚ)^k * x ∈ U := by
  let q := Rat.HeightOneSpectrum.primesEquiv v
  letI : Fact q.val.Prime := ⟨q.property⟩
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (0 : PadicInt q.val) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [map_zero] using! hU
  obtain ⟨k,hk⟩ := padicInt_exists_power_mul_subset (e.symm ⁻¹' U) hpre
  refine ⟨k,fun x => ?_⟩
  have hx := hk (e x)
  change e.symm ((q.val : PadicInt q.val)^k * e x) ∈ U at hx
  simpa only [map_mul,map_pow,map_natCast,e.symm_apply_apply] using! hx

end VasiuICM
#print axioms VasiuICM.rationalLocalIntegral_exists_power_mul_subset
