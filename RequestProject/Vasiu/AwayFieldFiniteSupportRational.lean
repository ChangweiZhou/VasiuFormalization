import RequestProject.Vasiu.AwayFieldFiniteSupportFraction
import RequestProject.Vasiu.AwayIntegralFiniteSupportDegree

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Produce a prime-to-p rational scalar and local integral units for an
actual nonzero finite-support family on the ORIGINAL away places. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (x : ∀ v : RationalAwayFromPPlaces p, v.val.adicCompletion ℚ)
variable (hx : ∀ v, x v ≠ 0) (h1 : ∀ᶠ v in Filter.cofinite, x v=1)

include hx h1 hp in
theorem awayFieldFiniteSupport_rational :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ Nat.Coprime a p ∧ Nat.Coprime b p ∧
      ∀ v : RationalAwayFromPPlaces p, ∃ u : (v.val.adicCompletionIntegers ℚ)ˣ,
        x v = ((u : v.val.adicCompletionIntegers ℚ) : v.val.adicCompletion ℚ) *
          ((a : v.val.adicCompletion ℚ)/(b : v.val.adicCompletion ℚ)) := by
  obtain ⟨af,bf,hf,hf1⟩ := awayFieldFiniteSupport_integral_fraction p x hx h1
  obtain ⟨a,ha,hap,hu⟩ := awayIntegralFiniteSupport_degree p hp af
    (fun v => (hf v).1) (hf1.mono (fun v h => h.1))
  obtain ⟨b,hb,hbp,hw⟩ := awayIntegralFiniteSupport_degree p hp bf
    (fun v => (hf v).2.1) (hf1.mono (fun v h => h.2))
  refine ⟨a,b,ha,hb,hap,hbp,?_⟩
  intro v
  obtain ⟨u,hu⟩ := hu v
  obtain ⟨w,hw⟩ := hw v
  refine ⟨u*w⁻¹,?_⟩
  have hr := (hf v).2.2
  rw [hu,hw] at hr
  push_cast at hr
  have hw0 : ((w : v.val.adicCompletionIntegers ℚ) : v.val.adicCompletion ℚ) ≠ 0 :=
    (Units.map (v.val.adicCompletionIntegers ℚ).subtype.toMonoidHom w).ne_zero
  have hbRat : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hb0 : (b : v.val.adicCompletion ℚ) ≠ 0 := by
    simpa only [map_natCast, map_zero] using!
      (algebraMap ℚ (v.val.adicCompletion ℚ)).injective.ne hbRat
  have hwinv : (((w⁻¹ : (v.val.adicCompletionIntegers ℚ)ˣ) : v.val.adicCompletionIntegers ℚ) :
      v.val.adicCompletion ℚ) = (((w : v.val.adicCompletionIntegers ℚ) : v.val.adicCompletion ℚ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact_mod_cast w.inv_val
  calc
    x v = (((u : v.val.adicCompletionIntegers ℚ) : v.val.adicCompletion ℚ) * a) /
        (((w : v.val.adicCompletionIntegers ℚ) : v.val.adicCompletion ℚ) * b) :=
      (eq_div_iff (mul_ne_zero hw0 hb0)).2 hr
    _ = _ := by
      push_cast
      rw [hwinv]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end VasiuICM
#print axioms VasiuICM.awayFieldFiniteSupport_rational
