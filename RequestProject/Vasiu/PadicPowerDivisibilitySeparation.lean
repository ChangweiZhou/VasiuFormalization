import Mathlib.NumberTheory.Padics.RingHoms

/-! Native q-power separation, transported only through an actual ring equivalence. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem padicPower_dvd_separated {q : ℕ} [Fact q.Prime]
    {A : Type*} [CommRing A] (e : A ≃+* PadicInt q) (x : A)
    (h : ∀ k : ℕ, (q : A)^k ∣ x) : x = 0 := by
  apply e.injective
  rw [map_zero]
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨y,hy⟩ := h k
  rw [hy,map_zero,map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast]
  rw [← Nat.cast_pow,ZMod.natCast_self,zero_mul]

end VasiuICM
#print axioms VasiuICM.padicPower_dvd_separated
