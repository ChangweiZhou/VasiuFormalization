import RequestProject.Vasiu.AwayAdelicFiniteDiagonalData

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Split an actual finite-support nonzero local field family into two
integral nonzero families, both literally one away from the SAME finite
support. No arbitrary denominator or excluded-prime change occurs. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ)
variable (x : ∀ v : RationalAwayFromPPlaces p, v.val.adicCompletion ℚ)
variable (hx : ∀ v, x v ≠ 0) (h1 : ∀ᶠ v in Filter.cofinite, x v=1)

include hx h1 in
theorem awayFieldFiniteSupport_integral_fraction :
    ∃ a b : ∀ v : RationalAwayFromPPlaces p, v.val.adicCompletionIntegers ℚ,
      (∀ v, a v ≠ 0 ∧ b v ≠ 0 ∧ x v * (b v : v.val.adicCompletion ℚ) = a v) ∧
      ∀ᶠ v in Filter.cofinite, a v=1 ∧ b v=1 := by
  classical
  let a : ∀ v : RationalAwayFromPPlaces p, v.val.adicCompletionIntegers ℚ :=
    fun v => if h : x v ∈ v.val.adicCompletionIntegers ℚ then ⟨x v,h⟩ else 1
  let b : ∀ v : RationalAwayFromPPlaces p, v.val.adicCompletionIntegers ℚ :=
    fun v => if h : x v ∈ v.val.adicCompletionIntegers ℚ then 1 else
      ⟨(x v)⁻¹, ((v.val.adicCompletionIntegers ℚ).mem_or_inv_mem (x v)).resolve_left h⟩
  refine ⟨a,b,?_,?_⟩
  · intro v
    by_cases hm : x v ∈ v.val.adicCompletionIntegers ℚ
    · simp only [a,b,hm,dif_pos,mul_one]
      refine ⟨?_,one_ne_zero,by simp⟩
      intro h
      exact hx v (congrArg Subtype.val h)
    · simp only [a,b,hm,dif_neg,OneMemClass.coe_one]
      refine ⟨one_ne_zero,?_,mul_inv_cancel₀ (hx v)⟩
      intro h
      exact inv_ne_zero (hx v) (congrArg Subtype.val h)
  · filter_upwards [h1] with v hv
    have hm : x v ∈ v.val.adicCompletionIntegers ℚ := by rw [hv]; exact one_mem _
    simp only [a,b,hm,dif_pos]
    exact ⟨Subtype.ext hv,True.intro⟩

end VasiuICM
#print axioms VasiuICM.awayFieldFiniteSupport_integral_fraction
