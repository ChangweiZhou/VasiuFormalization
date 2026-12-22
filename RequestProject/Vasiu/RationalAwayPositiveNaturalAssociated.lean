import RequestProject.Vasiu.RationalAwayPositiveUnitRigidity
import RequestProject.Vasiu.StandardModularAwayFromPIntegralSet
import Mathlib.Data.Rat.Lemmas

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Positive prime-to-p naturals associated by units of the
actual away integral product are equal. Local integrality is produced from
the literal product evaluation, not supplied as a new premise. -/
noncomputable section
namespace VasiuICM

private theorem rationalAway_unitAssociated_ratio_integral
    (p : ℕ) (A B : ℕ) (hB : 0<B)
    (u v : (RationalAwayFromPIntegralProduct p)ˣ)
    (h : (A:RationalAwayFromPIntegralProduct p)*(u:RationalAwayFromPIntegralProduct p) =
      (B:RationalAwayFromPIntegralProduct p)*(v:RationalAwayFromPIntegralProduct p)) :
    ∀ w : RationalAwayFromPPlaces p,
      algebraMap ℚ (w.val.adicCompletion ℚ) ((A:ℚ)/(B:ℚ)) ∈ w.val.adicCompletionIntegers ℚ := by
  intro w
  let O := w.val.adicCompletionIntegers ℚ
  let K := w.val.adicCompletion ℚ
  let ev : RationalAwayFromPIntegralProduct p →+* O :=
    Pi.evalRingHom (fun z : RationalAwayFromPPlaces p => z.val.adicCompletionIntegers ℚ) w
  let ul : Oˣ := Units.map ev.toMonoidHom u
  let vl : Oˣ := Units.map ev.toMonoidHom v
  let uf : Kˣ := Units.map O.subtype.toMonoidHom ul
  let vf : Kˣ := Units.map O.subtype.toMonoidHom vl
  have hi : (A:O)*(ul:O)=(B:O)*(vl:O) := by
    simpa only [ul, vl, Units.coe_map, MonoidHom.coe_coe, map_mul, map_natCast] using! congrArg ev h
  have hf : (A:K)*(uf:K)=(B:K)*(vf:K) := by
    simpa only [uf, vf, Units.coe_map, MonoidHom.coe_coe, map_mul, map_natCast] using! congrArg O.subtype hi
  have hbK : (B:K)≠0 := by
    intro hz
    have hzQ : (B:ℚ)=0 := (algebraMap ℚ K).injective (by simpa only [map_natCast, map_zero] using! hz)
    exact hB.ne' (by exact_mod_cast hzQ)
  have hr : (A:K)/(B:K) = (vf:K)*(uf:K)⁻¹ := by
    apply (div_eq_iff hbK).2
    calc
      (A:K) = ((A:K)*(uf:K))*(uf:K)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ uf.ne_zero, mul_one]
      _ = ((B:K)*(vf:K))*(uf:K)⁻¹ := congrArg (fun x : K => x*(uf:K)⁻¹) hf
      _ = ((vf:K)*(uf:K)⁻¹)*(B:K) := by ring
  have hc : (((vl*ul⁻¹ : Oˣ):O):K) = (vf:K)*(uf:K)⁻¹ := by
    change ((Units.map O.subtype.toMonoidHom (vl*ul⁻¹) : Kˣ) : K) = _
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [map_div₀, map_natCast, map_natCast, hr, ← hc]
  exact ((vl*ul⁻¹ : Oˣ):O).property

theorem rationalAway_positive_nat_associated_eq
    (p : ℕ) (hp : p.Prime) (A B : ℕ) (hA : 0<A) (hB : 0<B)
    (hAp : Nat.Coprime A p) (hBp : Nat.Coprime B p)
    (u v : (RationalAwayFromPIntegralProduct p)ˣ)
    (h : (A:RationalAwayFromPIntegralProduct p)*(u:RationalAwayFromPIntegralProduct p) =
      (B:RationalAwayFromPIntegralProduct p)*(v:RationalAwayFromPIntegralProduct p)) : A=B := by
  let r : ℚ := (A:ℚ)/(B:ℚ)
  have hr : 0<r := div_pos (by exact_mod_cast hA) (by exact_mod_cast hB)
  have hdenInt : (r.den:ℤ)∣(B:ℤ) := by
    simpa only [r, Rat.divInt_eq_div, Int.cast_natCast] using! Rat.den_dvd (A:ℤ) (B:ℤ)
  have hdenNat : r.den∣B := by exact_mod_cast hdenInt
  have hnumInt : r.num∣(A:ℤ) := by
    simpa only [r, Rat.divInt_eq_div, Int.cast_natCast] using!
      Rat.num_dvd (A:ℤ) (by exact_mod_cast hB.ne' : (B:ℤ)≠0)
  have hnumNat : r.num.natAbs∣A := by
    simpa only [Int.natAbs_natCast] using! Int.natAbs_dvd_natAbs.mpr hnumInt
  have hint := rationalAway_unitAssociated_ratio_integral p A B hB u v h
  have hinv : ∀ w : RationalAwayFromPPlaces p,
      algebraMap ℚ (w.val.adicCompletion ℚ) r⁻¹ ∈ w.val.adicCompletionIntegers ℚ := by
    simpa only [r, inv_div] using!
      rationalAway_unitAssociated_ratio_integral p B A hA v u h.symm
  have hr1 := rationalAway_positive_integral_unit_eq_one p hp r hr
    (Nat.Coprime.of_dvd_left hdenNat hBp) (Nat.Coprime.of_dvd_left hnumNat hAp) hint hinv
  have hrat : (A:ℚ)=(B:ℚ) := by
    have hbQ : (B:ℚ)≠0 := by exact_mod_cast hB.ne'
    exact (div_eq_one_iff_eq hbQ).mp hr1
  exact_mod_cast hrat

end VasiuICM
#print axioms VasiuICM.rationalAway_positive_nat_associated_eq
