import RequestProject.Verified.AmbientLieRepresentation
import RequestProject.Verified.FiniteSumLieDiagonal

/-!
# Lie compatibility of tensor-power infinitesimal actions

This proves from the slotwise Leibniz definition the bracket identity required
by §3 of `Vasiu_integral_models_streamlined.tex`.  It does not assume a tensor
power representation.
-/

universe uK uM
-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace VasiuICM

variable {k : Type uK} {M : Type uM}
variable [CommRing k] [AddCommGroup M] [Module k M]

-- Prefer the group instance over the independently available monoid instance;
-- endomorphism commutators require additive inverses.
attribute [local instance 100] PiTensorProduct.instAddCommGroup

local instance dualTensorPowerAddCommGroup (b : ℕ) :
    AddCommGroup (TensorPower k b (Module.Dual k M)) :=
  PiTensorProduct.instAddCommGroup

/-- **Same-slot commutator identity — §3.1.**  The commutator of two
insertions in one tensor slot is insertion of the commutator. -/
theorem tensorPowerSlotAction_same_commutator (n : ℕ) (r : Fin n)
    (X Y : Module.End k M) :
    ⁅tensorPowerSlotAction n r X, tensorPowerSlotAction n r Y⁆ =
      tensorPowerSlotAction n r ⁅X, Y⁆ := by
  -- Key lemma: composing two same-slot actions gives the slot action of composition
  have comp_eq : ∀ (A B : Module.End k M),
      (tensorPowerSlotAction n r A) * (tensorPowerSlotAction n r B) =
      tensorPowerSlotAction n r (A * B) := by
    intro A B
    simp only [tensorPowerSlotAction]
    have h : (PiTensorProduct.map fun i => if i = r then A else LinearMap.id) *
             (PiTensorProduct.map fun i => if i = r then B else LinearMap.id) =
             PiTensorProduct.map (fun i => if i = r then A * B else LinearMap.id) := by
      rw [← PiTensorProduct.map_mul]
      congr 1
      ext i
      by_cases hi : i = r <;> simp [hi]
    exact h
  simp only [Ring.lie_def]
  rw [comp_eq X Y, comp_eq Y X]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have hn : -(tensorPowerSlotAction n r (Y * X)) = tensorPowerSlotAction n r ((-1 : k) • (Y * X)) := by
    rw [tensorPowerSlotAction_smul]; rfl
  rw [hn, tensorPowerSlotAction_add]
  simp

/-- **Different-slot commutation — §3.1.**  Insertions in distinct tensor
slots commute. -/
theorem tensorPowerSlotAction_commute_of_ne (n : ℕ) {r s : Fin n}
    (hrs : r ≠ s) (X Y : Module.End k M) :
    (tensorPowerSlotAction n r X).comp (tensorPowerSlotAction n s Y) =
      (tensorPowerSlotAction n s Y).comp (tensorPowerSlotAction n r X) := by
  ext z
  simp [tensorPowerSlotAction_tprod]
  congr 1
  funext i
  by_cases hir : i = r <;> by_cases his : i = s <;> simp_all

/-- **Tensor-power Lie identity — §3.1.**  The actual slotwise Leibniz action
satisfies `D_[X,Y] = [D_X,D_Y]`. -/
theorem tensorPowerInfinitesimalAction_lie (n : ℕ)
    (X Y : Module.End k M) :
    tensorPowerInfinitesimalAction n ⁅X, Y⁆ =
      ⁅tensorPowerInfinitesimalAction n X,
        tensorPowerInfinitesimalAction n Y⁆ := by
  symm
  apply Finset.lie_sum_eq_sum_lie_diagonal
  · intro r
    rw [tensorPowerSlotAction_same_commutator]
  · intro r s hrs
    rw [Ring.lie_def]
    change (tensorPowerSlotAction n r X).comp (tensorPowerSlotAction n s Y) -
      (tensorPowerSlotAction n s Y).comp (tensorPowerSlotAction n r X) = 0
    rw [tensorPowerSlotAction_commute_of_ne n hrs]
    exact sub_self _

/-- **Contragredient Lie identity — §3.1.**  The mandatory negative sign makes
`X ↦ -Xᵈᵘᵃˡ` bracket preserving. -/
theorem dualInfinitesimalAction_lie (X Y : Module.End k M) :
    dualInfinitesimalAction ⁅X, Y⁆ =
      ⁅dualInfinitesimalAction X, dualInfinitesimalAction Y⁆ := by
  ext l m
  simp [dualInfinitesimalAction_apply_apply, Module.End.lie_apply]

/-- **Dual tensor-power Lie identity — §3.1.**  Slotwise tensor powers of the
negative contragredient action preserve brackets. -/
theorem dualTensorPowerInfinitesimalAction_lie (b : ℕ)
    (X Y : Module.End k M) :
    dualTensorPowerInfinitesimalAction b ⁅X, Y⁆ =
      ⁅(dualTensorPowerInfinitesimalAction b X :
          Module.End k (TensorPower k b (Module.Dual k M))),
        (dualTensorPowerInfinitesimalAction b Y :
          Module.End k (TensorPower k b (Module.Dual k M)))⁆ := by
  change tensorPowerInfinitesimalAction b (dualInfinitesimalAction ⁅X, Y⁆) = _
  rw [dualInfinitesimalAction_lie, tensorPowerInfinitesimalAction_lie]
  rfl

end VasiuICM
