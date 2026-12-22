import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel

/-! Literal divisibility reverses the ACTUAL principal-congruence subgroups. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem awayFromPIntegralMultiple_of_dvd {p : ℕ} {hp : p.Prime} {n m : ℕ}
    (h : n ∣ m) {x : RationalAwayFromPAdeleRing p hp}
    (hx : awayFromPIntegralMultiple p hp m x) : awayFromPIntegralMultiple p hp n x := by
  obtain ⟨c,rfl⟩ := h
  obtain ⟨a,ha,he⟩ := hx
  refine ⟨(c : RationalAwayFromPAdeleRing p hp)*a,?_,?_⟩
  · rw [RationalAwayFromPIntegralSet.mem_iff] at ha ⊢
    intro v
    change (c : v.val.adicCompletion ℚ)*a v ∈ v.val.adicCompletionIntegers ℚ
    have hc : ∀ k : ℕ, (k : v.val.adicCompletion ℚ) ∈ v.val.adicCompletionIntegers ℚ := by
      intro k
      induction k with
      | zero => exact (v.val.adicCompletionIntegers ℚ).toSubring.zero_mem
      | succ k ih =>
          simpa only [Nat.cast_succ] using!
            (v.val.adicCompletionIntegers ℚ).toSubring.add_mem ih
              (v.val.adicCompletionIntegers ℚ).toSubring.one_mem
    exact (v.val.adicCompletionIntegers ℚ).toSubring.mul_mem (hc c) (ha v)
  · simpa only [Nat.cast_mul,mul_assoc] using! he

theorem generalLinearTwoAwayFromPPrincipalLevel_antitone
    (p : ℕ) (hp : p.Prime) {n m : ℕ} (h : n ∣ m) :
    generalLinearTwoAwayFromPPrincipalLevel p hp m ≤
      generalLinearTwoAwayFromPPrincipalLevel p hp n := by
  intro g hg
  refine ⟨hg.1,?_⟩
  intro i j
  exact awayFromPIntegralMultiple_of_dvd h (hg.2 i j)

end VasiuICM
#print axioms VasiuICM.awayFromPIntegralMultiple_of_dvd
#print axioms VasiuICM.generalLinearTwoAwayFromPPrincipalLevel_antitone
