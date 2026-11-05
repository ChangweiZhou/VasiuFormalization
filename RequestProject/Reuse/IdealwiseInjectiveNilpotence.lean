import Mathlib.RingTheory.Ideal.Maps
namespace VasiuICM
universe uA uB
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B]
  (f : A →+* B) (J : Ideal A) (K : Ideal B)
  (hmap : Ideal.map f J ≤ K) (hf : Set.InjOn f (J : Set A))

include hmap hf in
theorem ideal_pow_eq_bot_of_injOn (d : ℕ) (hd : 0 < d) (hK : K^d = ⊥) : J^d = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hxJ : x ∈ J := Ideal.pow_le_self (Nat.ne_of_gt hd) hx
  have hpow : Ideal.map f (J^d) ≤ K^d := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hmap d
  have hfx : f x = 0 := by
    have hm := hpow (Ideal.mem_map_of_mem f hx)
    rw [hK] at hm
    exact hm
  change x = 0
  exact hf hxJ J.zero_mem (hfx.trans (map_zero f).symm)

include hmap hf in
theorem ideal_pow_succ_eq_bot_of_injOn (d : ℕ) (hK : K^d = ⊥) : J^(d+1) = ⊥ := by
  apply ideal_pow_eq_bot_of_injOn A B f J K hmap hf (d+1) (Nat.zero_lt_succ d)
  apply le_antisymm _ bot_le
  exact (Ideal.pow_le_pow_right (Nat.le_succ d)).trans (le_of_eq hK)

end VasiuICM
