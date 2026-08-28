import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.GroupTheory.MonoidLocalization.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Infinitesimal action on tensor powers

This formalizes the Leibniz action on the tensor powers used in Sections 3.1--3.3
of `Vasiu_integral_models_streamlined.tex`.

**Warning.** `PiTensorProduct.map` (and the notation sometimes described as
`TensorPower.map X`) applies `X` in every slot.  It is polynomial of degree `n`
in `X`, and is not the infinitesimal tensor-power action.  The action below is
the sum of maps inserting `X` in exactly one slot.
-/

universe uK uM
namespace VasiuICM

variable {k : Type uK} {M : Type uM}
variable [CommRing k] [AddCommGroup M] [Module k M]

/-- **One-slot insertion in the tensor action of §3.1.**  Insert `X` at slot
`r` and the identity at every other slot.  This must not be confused with
applying `X` in every slot via `PiTensorProduct.map (fun _ => X)`. -/
noncomputable def tensorPowerSlotAction (n : ℕ) (r : Fin n)
    (X : Module.End k M) : Module.End k (TensorPower k n M) :=
  PiTensorProduct.map (fun i => if i = r then X else LinearMap.id)

/-- The source's one-slot insertion formula on a pure tensor. -/
@[simp] theorem tensorPowerSlotAction_tprod (n : ℕ) (r : Fin n)
    (X : Module.End k M) (m : Fin n → M) :
    tensorPowerSlotAction n r X (PiTensorProduct.tprod k m) =
      PiTensorProduct.tprod k (fun i => if i = r then X (m i) else m i) := by
  rw [tensorPowerSlotAction, PiTensorProduct.map_tprod]
  congr 1
  funext i
  by_cases h : i = r <;> simp [h]

/-- One-slot insertion is additive in the infinitesimal endomorphism. -/
theorem tensorPowerSlotAction_add (n : ℕ) (r : Fin n)
    (X Y : Module.End k M) :
    tensorPowerSlotAction n r (X + Y) =
      tensorPowerSlotAction n r X + tensorPowerSlotAction n r Y := by
  let f : Fin n → Module.End k M := fun _ => LinearMap.id
  have hu (Z : Module.End k M) :
      (fun i : Fin n => if i = r then Z else LinearMap.id) =
        Function.update f r Z := by
    funext i
    by_cases h : i = r
    · subst i; simp
    · simp [f, h]
  simp only [tensorPowerSlotAction, hu]
  exact PiTensorProduct.map_update_add f r X Y

/-- One-slot insertion is homogeneous in the infinitesimal endomorphism. -/
theorem tensorPowerSlotAction_smul (n : ℕ) (r : Fin n) (c : k)
    (X : Module.End k M) :
    tensorPowerSlotAction n r (c • X) = c • tensorPowerSlotAction n r X := by
  let f : Fin n → Module.End k M := fun _ => LinearMap.id
  have hu (Z : Module.End k M) :
      (fun i : Fin n => if i = r then Z else LinearMap.id) =
        Function.update f r Z := by
    funext i
    by_cases h : i = r
    · subst i; simp
    · simp [f, h]
  simp only [tensorPowerSlotAction, hu]
  exact PiTensorProduct.map_update_smul f r c X

/-- **Tensor-power infinitesimal action — §3.1 tensor convention.**  This is
the Leibniz sum of inserting `X` in one slot, not the all-slots map
`PiTensorProduct.map (fun _ => X)`. -/
noncomputable def tensorPowerInfinitesimalAction (n : ℕ) :
    Module.End k M →ₗ[k] Module.End k (TensorPower k n M) where
  toFun X := ∑ r : Fin n, tensorPowerSlotAction n r X
  map_add' X Y := by
    simp_rw [tensorPowerSlotAction_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp_rw [tensorPowerSlotAction_smul, Finset.smul_sum]
    rfl

/-- The degree-zero tensor power has zero infinitesimal action. -/
@[simp] theorem tensorPowerInfinitesimalAction_zero (X : Module.End k M) :
    tensorPowerInfinitesimalAction 0 X = 0 := by
  rfl

/-- The degree-one tensor-power action is the original endomorphism, expressed
on the pinned `PiTensorProduct` carrier. -/
theorem tensorPowerInfinitesimalAction_one (X : Module.End k M) :
    tensorPowerInfinitesimalAction 1 X = tensorPowerSlotAction 1 0 X := by
  simp [tensorPowerInfinitesimalAction]

/-- Additivity exposed from linearity for the source's tensor-power action. -/
@[simp] theorem tensorPowerInfinitesimalAction_add (n : ℕ)
    (X Y : Module.End k M) :
    tensorPowerInfinitesimalAction n (X + Y) =
      tensorPowerInfinitesimalAction n X + tensorPowerInfinitesimalAction n Y := by
  exact map_add _ _ _

/-- Homogeneity exposed from linearity for the source's tensor-power action. -/
@[simp] theorem tensorPowerInfinitesimalAction_smul (n : ℕ) (c : k)
    (X : Module.End k M) :
    tensorPowerInfinitesimalAction n (c • X) =
      c • tensorPowerInfinitesimalAction n X := by
  exact map_smul _ _ _

/-- **Closed Leibniz formula on pure tensors — §3.1.**  The action is the sum
over tensor slots of replacing exactly one factor by its image under `X`. -/
theorem tensorPowerInfinitesimalAction_tprod (n : ℕ) (X : Module.End k M)
    (m : Fin n → M) :
    tensorPowerInfinitesimalAction n X (PiTensorProduct.tprod k m) =
      ∑ r : Fin n,
        PiTensorProduct.tprod k (fun i => if i = r then X (m i) else m i) := by
  change (∑ r : Fin n, tensorPowerSlotAction n r X)
      (PiTensorProduct.tprod k m) = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r hr
  exact tensorPowerSlotAction_tprod n r X m

/-- **Negative contragredient action — §3.1 dual tensor convention.**
It sends a functional to the negative of its composite with `X`; the minus
sign is essential. -/
noncomputable def dualInfinitesimalAction :
    Module.End k M →ₗ[k] Module.End k (Module.Dual k M) where
  toFun X := -X.dualMap
  map_add' X Y := by
    ext l m
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.add_apply,
      map_add]
    abel
  map_smul' c X := by
    ext l m
    simp

/-- Evaluation formula for the source's negative contragredient action. -/
@[simp] theorem dualInfinitesimalAction_apply_apply (X : Module.End k M)
    (l : Module.Dual k M) (m : M) :
    dualInfinitesimalAction X l m = -l (X m) := by
  rfl

/-- The zero endomorphism acts trivially on the dual. -/
@[simp] theorem dualInfinitesimalAction_zero :
    dualInfinitesimalAction (k := k) (M := M) 0 = 0 := by exact map_zero _

/-- Additivity of the source's contragredient action. -/
@[simp] theorem dualInfinitesimalAction_add (X Y : Module.End k M) :
    dualInfinitesimalAction (X + Y) =
      dualInfinitesimalAction X + dualInfinitesimalAction Y := by exact map_add _ _ _

/-- Homogeneity of the source's contragredient action. -/
@[simp] theorem dualInfinitesimalAction_smul (c : k) (X : Module.End k M) :
    dualInfinitesimalAction (c • X) = c • dualInfinitesimalAction X := by
  exact map_smul _ _ _

/-- Tensor-power action on dual factors in §3.1, obtained from the negative
contragredient action in each dual slot. -/
noncomputable def dualTensorPowerInfinitesimalAction (b : ℕ) :
    Module.End k M →ₗ[k] Module.End k (TensorPower k b (Module.Dual k M)) :=
  (tensorPowerInfinitesimalAction (k := k) (M := Module.Dual k M) b).comp
    dualInfinitesimalAction

-- Regression checks, including unequal scalar/module universes.
example (X : Module.End k M) : tensorPowerInfinitesimalAction 0 X = 0 := by simp
example (X : Module.End k M) :
    tensorPowerInfinitesimalAction 1 X = tensorPowerSlotAction 1 0 X := by
  exact tensorPowerInfinitesimalAction_one X
example (X : Module.End k M) (m : Fin 2 → M) :
    tensorPowerInfinitesimalAction 2 X (PiTensorProduct.tprod k m) =
      ∑ r : Fin 2, PiTensorProduct.tprod k
        (fun i => if i = r then X (m i) else m i) := by
  exact tensorPowerInfinitesimalAction_tprod 2 X m

end VasiuICM
