import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The diagonal-invariants lemma for the split order-two factor (new-prompt §9, Case A)

In the split case of the order-two factor dichotomy the finite base-changed
algebra decomposes as `C ≃ F × F` with the nonidentity element of `Q_i` acting by
swapping the two factors.  The invariant subring of the swap is exactly the
diagonal, and the diagonal map `F → F × F`, `a ↦ (a, a)`, is a ring isomorphism
onto it.  Combined with the verified `C^{Q_i} = R_i`, in the split case this
forces `F ≃ R_i`, so the selected factor is trivial (hence finite étale).

This is the algebraic core requested for Case A ("do not merely cite trivial
stabilizer implies split without proving the diagonal-invariants argument").

Main declarations:

* `VasiuICM.Verified.swap_fixed_iff` — `Prod.swap x = x ↔ x.1 = x.2` (diagonal).
* `VasiuICM.Verified.diagonalRingHom` — the diagonal `F →+* F × F`.
* `VasiuICM.Verified.swapFixedSubring` — the swap-fixed subring `{x | x.1 = x.2}`.
* `VasiuICM.Verified.range_diagonalRingHom_eq_swapFixed` — its range is the swap-
  fixed subring.
* `VasiuICM.Verified.diagonalRingEquiv_swapFixed` — `F ≃+* (swap-fixed subring)`.
-/

namespace VasiuICM.Verified

variable (F : Type*) [CommRing F]

/-- The diagonal ring homomorphism `F →+* F × F`, `a ↦ (a, a)`. -/
def diagonalRingHom : F →+* F × F where
  toFun a := (a, a)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem diagonalRingHom_apply (a : F) : diagonalRingHom F a = (a, a) := rfl

theorem diagonalRingHom_injective : Function.Injective (diagonalRingHom F) :=
  fun _ _ h => congrArg Prod.fst h

/-- The swap-fixed elements form a subring of `F × F` (the diagonal). -/
def swapFixedSubring : Subring (F × F) where
  carrier := {x | x.1 = x.2}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul] at *; rw [ha, hb]
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *; rw [ha, hb]
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg] at *; rw [ha]

@[simp] theorem mem_swapFixedSubring {x : F × F} :
    x ∈ swapFixedSubring F ↔ x.1 = x.2 := Iff.rfl

variable {F}

omit [CommRing F] in
/-- An element of `F × F` is fixed by the swap iff it lies on the diagonal. -/
theorem swap_fixed_iff (x : F × F) : Prod.swap x = x ↔ x.1 = x.2 := by
  rw [Prod.ext_iff]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h⟩⟩

variable (F)

/-- **The range of the diagonal is the swap-fixed subring** (new-prompt §9, Case A). -/
theorem range_diagonalRingHom_eq_swapFixed :
    (diagonalRingHom F).range = swapFixedSubring F := by
  ext x
  simp only [RingHom.mem_range, mem_swapFixedSubring, diagonalRingHom_apply]
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro h; exact ⟨x.1, by rw [Prod.ext_iff]; exact ⟨rfl, h⟩⟩

/-- **The diagonal is a ring isomorphism onto the swap-fixed subring**
`F ≃+* (F × F)^{swap}` (new-prompt §9, Case A).

Together with the verified identity `C^{Q_i} = R_i`, in the split case
`C ≃ F × F` (swap action) this yields `R_i ≃ F`, so the selected factor is trivial. -/
noncomputable def diagonalRingEquiv_swapFixed : F ≃+* swapFixedSubring F :=
  RingEquiv.ofBijective ((diagonalRingHom F).codRestrict (swapFixedSubring F)
      (fun a => by rw [mem_swapFixedSubring]; rfl))
    ⟨fun a b h => diagonalRingHom_injective F (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      rw [mem_swapFixedSubring] at hx
      exact ⟨x.1, Subtype.ext (by rw [Prod.ext_iff]; exact ⟨rfl, hx⟩)⟩⟩

end VasiuICM.Verified
