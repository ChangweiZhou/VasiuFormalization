/-
Copyright (c) 2020 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard

Extracted 2026-10-09 from Mathlib/RingTheory/DiscreteValuationRing/Basic.lean
at mathlib4 commit db584cd6d46c92f209a44c0f1c829460d327499d,
blob 70c655827665ef8489b94d7c4eca1fd74ca54f79.
Only the ideal-order classification and finite quotient length section is
ported to the project's existing Lean 4.28 Mathlib. Unavailable elaborator
options are omitted. See MathlibDVRLength/SOURCE.json and LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length

set_option autoImplicit false

open Ideal IsLocalRing Submodule.IsPrincipal

namespace IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

lemma addVal_eq_iff_associated (x y : R) :
    addVal R x = addVal R y ↔ Associated x y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · simp_all only [AddValuation.map_zero]
      rw [addVal_eq_top_iff.mp h.symm]
    by_cases hy : y = 0
    · simp_all only [AddValuation.map_zero, associated_zero_iff_eq_zero]
      exact hx (addVal_eq_top_iff.mp h)
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
    obtain ⟨m, α, hx'⟩ := eq_unit_mul_pow_irreducible hx hϖ
    obtain ⟨n, β, hy'⟩ := eq_unit_mul_pow_irreducible hy hϖ
    simp only [hx', AddValuation.map_mul, addVal_eq_zero_of_unit, AddValuation.map_pow,
      nsmul_eq_mul, zero_add, hy', associated_unit_mul_right_iff,
      associated_unit_mul_left_iff] at h ⊢
    simp only [addVal_uniformizer hϖ, mul_one, ENat.coe_inj] at h
    rw [h]
    exact Associates.mk_eq_mk_iff_associated.mp rfl
  · rintro ⟨u, rfl⟩
    simp_all

variable (R)

/-- The ideals of a discrete valuation ring are exactly the powers of the maximal ideal. -/
@[simps apply]
noncomputable def idealOrderIsoENat : Ideal R ≃o ENatᵒᵈ where
  toFun I := .toDual (addVal R (generator I))
  invFun n := n.ofDual.recTopCoe ⊥ (fun n ↦ maximalIdeal R ^ n)
  left_inv I := by
    let x := generator I
    suffices (addVal R x).recTopCoe ⊥ (fun n ↦ maximalIdeal R ^ n) = span {x} by
      rwa [Ideal.span_singleton_generator] at this
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
      obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible hx0 hϖ
      rw [hu, addVal_def' u hϖ, span_singleton_mul_left_unit u.isUnit,
        ENat.recTopCoe_coe, hϖ.maximalIdeal_eq, span_singleton_pow]
  right_inv n := by
    obtain ⟨k, rfl⟩ := OrderDual.toDual.surjective n
    dsimp
    induction k with
    | top =>
      rw [ENat.recTopCoe_top,
        (eq_bot_iff_generator_eq_zero (⊥ : Ideal R)).mp rfl, addVal_zero]
    | coe k =>
      obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
      rw [OrderDual.toDual_inj, ENat.recTopCoe_coe, hϖ.maximalIdeal_eq,
        span_singleton_pow, ← hϖ.addVal_pow k, addVal_eq_iff_associated]
      exact associated_generator_span_self (ϖ ^ k)
  map_rel_iff' {I J} := by
    simp [addVal_le_iff_dvd, ← span_singleton_le_span_singleton]

@[simp]
theorem idealOrderIsoENat_symm_apply_coe (n : ℕ) :
    (idealOrderIsoENat R).symm (OrderDual.toDual (n : ENat)) = maximalIdeal R ^ n :=
  rfl

variable {R} in
theorem idealOrderIsoENat_symm_apply_coe_of_irreducible (n : ℕ) {ϖ : R} (hϖ : Irreducible ϖ) :
    (idealOrderIsoENat R).symm (OrderDual.toDual (n : ENat)) = Ideal.span {ϖ ^ n} := by
  rw [idealOrderIsoENat_symm_apply_coe, hϖ.maximalIdeal_eq, span_singleton_pow]

theorem coheight_pow_maximalIdeal (n : ℕ) : Order.coheight (maximalIdeal R ^ n) = n := by
  simpa only [idealOrderIsoENat_symm_apply_coe, Order.coheight_toDual, Order.height_enat] using!
    Order.coheight_orderIso (idealOrderIsoENat R).symm (OrderDual.toDual (n : ENat))

theorem length_quotient_pow_maximalIdeal (n : ℕ) :
    Module.length R (R ⧸ maximalIdeal R ^ n) = n := by
  rw [Module.length_quotient, coheight_pow_maximalIdeal]


end IsDiscreteValuationRing

