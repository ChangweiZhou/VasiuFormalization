import Mathlib.NumberTheory.Padics.RingHoms

/-! Actual reconstruction of a compatible scalar prime-power residue sequence,
using the native integer-sequence p-adic completion, with exact residue readbacks. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem padicCompatibleResidues_exists {q : ℕ} [Fact q.Prime]
    (a : ∀ k : ℕ, ZMod (q^k))
    (ha : ∀ k : ℕ, ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q^k))
      (a (k+1)) = a k) :
    ∃ x : PadicInt q, ∀ k : ℕ, PadicInt.toZModPow k x = a k := by
  let f : ℕ → ℤ := fun k => (a k).val
  have hi : ∀ k : ℕ, (q : ℤ)^k ∣ f (k+1)-f k := by
    intro k
    have hv : ((a (k+1)).val : ZMod (q^k)) =
        ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q^k)) (a (k+1)) := by
      rw [ZMod.natCast_val,ZMod.castHom_apply]
    change (q : ℤ)^k ∣ ((a (k+1)).val : ℤ) - ((a k).val : ℤ)
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,
      Int.cast_natCast,Int.cast_natCast,hv,ha,ZMod.natCast_zmod_val,sub_self]
  refine ⟨PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f q hi),?_⟩
  intro k
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f q hi k]
  simpa only [f,Int.cast_natCast] using! ZMod.natCast_zmod_val (a k)

end VasiuICM
#print axioms VasiuICM.padicCompatibleResidues_exists
