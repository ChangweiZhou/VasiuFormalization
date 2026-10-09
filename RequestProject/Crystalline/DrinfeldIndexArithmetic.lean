import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The subgroup of lower-level indices

For `m ∣ n`, multiplication by `n / m` identifies the lower-level indices with
the indices annihilated by `m`. These elementary formulas will identify the
actual lower torsion kernel inside a split intrinsic Drinfeld basis.
-/

namespace VasiuICM.DrinfeldIndex

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Residues written as their bounded natural representatives. -/
def residueFinEquiv : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun x := (x.val : ZMod n)
  left_inv x := x.natCast_zmod_val
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

/-- The coordinate order used by the donor's quotient/remainder tuple. -/
def pairEquiv : (ZMod n × ZMod n) ≃ Fin (n * n) :=
  (Equiv.prodCongr residueFinEquiv residueFinEquiv).trans finProdFinEquiv

@[simp] theorem pairEquiv_val_div (x : ZMod n × ZMod n) :
    (pairEquiv x).val / n = x.1.val := by
  change (x.2.val + n * x.1.val) / n = x.1.val
  rw [Nat.add_mul_div_left _ _ (NeZero.pos n), Nat.div_eq_of_lt x.2.val_lt,
    Nat.zero_add]

@[simp] theorem pairEquiv_val_mod (x : ZMod n × ZMod n) :
    (pairEquiv x).val % n = x.2.val := by
  change (x.2.val + n * x.1.val) % n = x.2.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.val_lt]

/-- The index of a lower-level section, viewed in the upper-level index group. -/
def lower (x : ZMod m) : ZMod n := ((n / m * x.val : ℕ) : ZMod n)

lemma quotient_pos (hmn : m ∣ n) : 0 < n / m :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hmn) (NeZero.pos m)

lemma lower_bound (hmn : m ∣ n) (x : ZMod m) : n / m * x.val < n := by
  calc n / m * x.val < n / m * m :=
      Nat.mul_lt_mul_of_pos_left x.val_lt (quotient_pos hmn)
    _ = n := by rw [Nat.mul_comm, Nat.mul_div_cancel' hmn]

@[simp] lemma lower_val (hmn : m ∣ n) (x : ZMod m) :
    (lower (n := n) x).val = n / m * x.val :=
  ZMod.val_natCast_of_lt (lower_bound hmn x)

lemma lower_injective (hmn : m ∣ n) : Function.Injective (lower (m := m) (n := n)) := by
  intro x y h
  have hv := congrArg ZMod.val h
  rw [lower_val hmn, lower_val hmn] at hv
  have hxy : x.val = y.val := Nat.eq_of_mul_eq_mul_left (quotient_pos hmn) hv
  calc x = (x.val : ZMod m) := x.natCast_zmod_val.symm
    _ = (y.val : ZMod m) := congrArg (fun a : ℕ => (a : ZMod m)) hxy
    _ = y := y.natCast_zmod_val

/-- A point of the upper index ring is `m`-torsion exactly at the expected stride. -/
lemma mul_eq_zero_iff_dvd_val (hmn : m ∣ n) (x : ZMod n) :
    (m : ZMod n) * x = 0 ↔ n / m ∣ x.val := by
  have hc : (m : ZMod n) * x = ((m * x.val : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, x.natCast_zmod_val]
  rw [hc, ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' hmn]
  exact Nat.mul_dvd_mul_iff_left (NeZero.pos m)

/-- Every `m`-torsion index has a unique lower-level index. -/
lemma mul_eq_zero_iff_exists_lower (hmn : m ∣ n) (x : ZMod n) :
    (m : ZMod n) * x = 0 ↔ ∃! y : ZMod m, lower (n := n) y = x := by
  rw [mul_eq_zero_iff_dvd_val hmn]
  constructor
  · intro hx
    have hd := quotient_pos hmn
    have ha : x.val / (n / m) < m := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.mul_div_cancel' hmn]
      exact x.val_lt
    let y : ZMod m := (x.val / (n / m) : ℕ)
    have hy : lower (n := n) y = x := by
      change ((n / m * y.val : ℕ) : ZMod n) = x
      rw [show y.val = x.val / (n / m) from ZMod.val_natCast_of_lt ha,
        Nat.mul_div_cancel' hx, x.natCast_zmod_val]
    exact ⟨y, hy, fun z hz => lower_injective hmn (hz.trans hy.symm)⟩
  · rintro ⟨y, hy, _⟩
    rw [← hy, lower_val hmn]
    exact dvd_mul_right _ _

/-- The explicit equivalence used to enumerate the lower torsion components. -/
noncomputable def torsionEquiv (hmn : m ∣ n) :
    ZMod m ≃ {x : ZMod n // (m : ZMod n) * x = 0} :=
  Equiv.ofBijective
    (fun y => ⟨lower y, (mul_eq_zero_iff_dvd_val hmn _).mpr (by
      rw [lower_val hmn]
      exact dvd_mul_right _ _)⟩)
    ⟨fun _ _ h => lower_injective hmn (congrArg Subtype.val h), fun x => by
      obtain ⟨y, hy, _⟩ := (mul_eq_zero_iff_exists_lower hmn x.1).mp x.2
      exact ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem torsionEquiv_apply (hmn : m ∣ n) (y : ZMod m) :
    (torsionEquiv hmn y).1 = lower (n := n) y := rfl

end VasiuICM.DrinfeldIndex
