import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Int.WithZero
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Tactic.LinearCombination

/-! A local selector for U−V=1 uses the valuation threshold 1. The selected
entry need not be integral, but its inverse always is. -/
noncomputable section
open scoped WithZero
namespace VasiuICM.ValuationUnitDifferenceSelector

 def select {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (U V : F) : F :=
  if 1 ≤ v U then U else V

 theorem select_valuation_ge_one {F : Type*} [Field F]
    (v : Valuation F ℤᵐ⁰) (U V : F) (h : U-V=1) :
    1 ≤ v (select v U V) := by
  classical
  by_cases hU : 1 ≤ v U
  · simpa only [select,if_pos hU] using! hU
  · rw [select,if_neg hU]
    have hV : V = U-1 := by linear_combination -h
    have hsmall : v U < v 1 := by simpa only [map_one] using! lt_of_not_ge hU
    rw [hV,v.map_sub_eq_of_lt_right hsmall,map_one]

 theorem select_ne_zero {F : Type*} [Field F]
    (v : Valuation F ℤᵐ⁰) (U V : F) (h : U-V=1) : select v U V ≠ 0 := by
  intro hz
  have hh := select_valuation_ge_one v U V h
  rw [hz,map_zero] at hh
  exact (not_le_of_gt zero_lt_one) hh

 theorem select_inverse_valuation_le_one {F : Type*} [Field F]
    (v : Valuation F ℤᵐ⁰) (U V : F) (h : U-V=1) :
    v (select v U V)⁻¹ ≤ 1 := by
  rw [v.map_inv]
  exact inv_le_one_of_one_le₀ (select_valuation_ge_one v U V h)

end VasiuICM.ValuationUnitDifferenceSelector
#print axioms VasiuICM.ValuationUnitDifferenceSelector.select_inverse_valuation_le_one
