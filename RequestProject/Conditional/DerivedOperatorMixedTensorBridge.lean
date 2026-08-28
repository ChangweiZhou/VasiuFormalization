import RequestProject.Conditional.DerivedOperatorTensorCarrierBridge
import RequestProject.Conditional.EndTraceRestrictionData
import RequestProject.Verified.FourFactorTensorPermutation
import RequestProject.Verified.GroupedTensorToMixedTensor
import RequestProject.Verified.DerivedToricTensorDegrees

/-!
# The source's three derived operators as mixed tensors

This file performs exactly the canonical carrier flattening asserted in §3.2 of
`Vasiu_integral_models_streamlined.tex`.  It turns the already constructed
operators `π₀`, `B`, and `B*` into actual mixed tensors of bidegree `(2,2)` and
packages them as the source's three-member family.  It makes no invariance,
stabilizer, or reductivity claim.
-/

open TensorProduct
open VasiuICM

universe uR uM

variable (R : Type uR) (M : Type uM)
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]

noncomputable local instance endTensorFiniteForMixedBridge :
    Module.Finite R (TensorProduct R M (Module.Dual R M)) :=
  Module.Finite.tensorProduct R M (Module.Dual R M)

noncomputable local instance endomorphismFreeForMixedBridge :
    Module.Free R (Module.End R M) :=
  Module.Free.of_equiv (endomorphismTensorEquiv R M)

noncomputable local instance endomorphismFiniteForMixedBridge :
    Module.Finite R (Module.End R M) :=
  Module.Finite.equiv (endomorphismTensorEquiv R M)

/-- **Canonical mixed-tensor carrier of the projector `π₀` in §3.2.**
It flattens `End(M) ⊗ End(M)*`, then uses the outer/inner permutation to put
both primal factors before both dual factors. -/
noncomputable def projectorCarrierToMixedTensorEquiv :
    (Module.End R M →ₗ[R] Module.End R M) ≃ₗ[R]
      MixedTensorComponent R M 2 2 :=
  (projectorCarrierEquiv R M).trans
    ((TensorProduct.congr (endomorphismToTensorEquiv R M)
      (dualEndomorphismTensorEquiv R M)).trans
    ((tensorFourOuterInnerEquiv R M (Module.Dual R M)
      (Module.Dual R M) M).trans
      (groupedTensorToMixedTensorEquiv R M)))

/-- **Pure rank-one carrier formula for the projector tensor in §3.2.** -/
@[simp] theorem projectorCarrierToMixedTensorEquiv_pure
    (m n : M) (f g : Module.Dual R M) :
    projectorCarrierToMixedTensorEquiv R M
      ((projectorCarrierEquiv R M).symm
        (endomorphismTensorEquiv R M (m ⊗ₜ[R] f) ⊗ₜ[R]
          (dualEndomorphismTensorEquiv R M).symm (g ⊗ₜ[R] n))) =
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases m (fun _ => n) i) ⊗ₜ[R]
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases f (fun _ => g) i) := by
  simp only [projectorCarrierToMixedTensorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, endomorphismToTensorEquiv]
  rw [(endomorphismTensorEquiv R M).symm_apply_apply]
  simp

/-- **Canonical mixed-tensor carrier of the Killing operator `B` in §3.2.**
It converts both dual-endomorphism factors, interchanges the middle factors,
then commutes the grouped dual and primal pairs. -/
noncomputable def killingCarrierToMixedTensorEquiv :
    (Module.End R M →ₗ[R] Module.Dual R (Module.End R M)) ≃ₗ[R]
      MixedTensorComponent R M 2 2 :=
  (killingCarrierEquiv R M).trans
    ((TensorProduct.congr (dualEndomorphismTensorEquiv R M)
      (dualEndomorphismTensorEquiv R M)).trans
    ((tensorFourInterchangeEquiv R (Module.Dual R M) M
      (Module.Dual R M) M).trans
    ((TensorProduct.comm R
      (TensorProduct R (Module.Dual R M) (Module.Dual R M))
      (TensorProduct R M M)).trans
      (groupedTensorToMixedTensorEquiv R M))))

/-- **Pure carrier formula for the Killing tensor `B` in §3.2.** -/
@[simp] theorem killingCarrierToMixedTensorEquiv_pure
    (m n : M) (f g : Module.Dual R M) :
    killingCarrierToMixedTensorEquiv R M
      ((killingCarrierEquiv R M).symm
        ((dualEndomorphismTensorEquiv R M).symm (f ⊗ₜ[R] m) ⊗ₜ[R]
          (dualEndomorphismTensorEquiv R M).symm (g ⊗ₜ[R] n))) =
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases m (fun _ => n) i) ⊗ₜ[R]
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases f (fun _ => g) i) := by
  simp [killingCarrierToMixedTensorEquiv]

/-- **Canonical mixed-tensor carrier of the inverse Killing operator `B*` in
§3.2.**  It converts both endomorphism factors and interchanges their middle
factors. -/
noncomputable def inverseKillingCarrierToMixedTensorEquiv :
    (Module.Dual R (Module.End R M) →ₗ[R] Module.End R M) ≃ₗ[R]
      MixedTensorComponent R M 2 2 :=
  (inverseKillingEndTensorEquiv R M).trans
    ((TensorProduct.congr (endomorphismToTensorEquiv R M)
      (endomorphismToTensorEquiv R M)).trans
    ((tensorFourInterchangeEquiv R M (Module.Dual R M)
      M (Module.Dual R M)).trans
      (groupedTensorToMixedTensorEquiv R M)))

/-- **Pure carrier formula for the inverse Killing tensor `B*` in §3.2.** -/
@[simp] theorem inverseKillingCarrierToMixedTensorEquiv_pure
    (m n : M) (f g : Module.Dual R M) :
    inverseKillingCarrierToMixedTensorEquiv R M
      ((inverseKillingEndTensorEquiv R M).symm
        (endomorphismTensorEquiv R M (m ⊗ₜ[R] f) ⊗ₜ[R]
          endomorphismTensorEquiv R M (n ⊗ₜ[R] g))) =
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases m (fun _ => n) i) ⊗ₜ[R]
      PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases f (fun _ => g) i) := by
  simp only [inverseKillingCarrierToMixedTensorEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, endomorphismToTensorEquiv]
  rw [(endomorphismTensorEquiv R M).symm_apply_apply,
    (endomorphismTensorEquiv R M).symm_apply_apply]
  simp

namespace DerivedOperatorMixedTensors

variable {R M} (D : EndTraceKillingOperatorData R M)

/-- **Actual projector mixed tensor `π₀` from §3.2.**  This is constructed by
applying the canonical carrier equivalence to the source-derived operator. -/
noncomputable def projectorTensor : MixedTensorComponent R M 2 2 :=
  projectorCarrierToMixedTensorEquiv R M D.projector

/-- **Actual Killing mixed tensor `B` from §3.2.**  This is constructed from the
source-derived Killing operator, not supplied as arbitrary tensor data. -/
noncomputable def killingTensor : MixedTensorComponent R M 2 2 :=
  killingCarrierToMixedTensorEquiv R M D.B

/-- **Actual inverse-Killing mixed tensor `B*` from §3.2.**  This is constructed
from the source-derived inverse operator. -/
noncomputable def inverseKillingTensor : MixedTensorComponent R M 2 2 :=
  inverseKillingCarrierToMixedTensorEquiv R M D.Bstar

/-- **The explicit three-member derived tensor family of §3.2.** -/
noncomputable def family : MixedTensorFamily R M (Fin 3) :=
  derivedTensorFamily (projectorTensor D) (killingTensor D) (inverseKillingTensor D)

/-- **Zeroth member of the actual family in §3.2: the projector tensor.** -/
@[simp] theorem family_tensor_zero : (family D).tensor 0 = projectorTensor D := by
  rfl

/-- **First member of the actual family in §3.2: the Killing tensor.** -/
@[simp] theorem family_tensor_one : (family D).tensor 1 = killingTensor D := by
  rfl

/-- **Second member of the actual family in §3.2: the inverse-Killing tensor.** -/
@[simp] theorem family_tensor_two : (family D).tensor 2 = inverseKillingTensor D := by
  rfl

/-- **Every member of the actual source family in §3.2 has degree four.** -/
@[simp] theorem family_memberDegree (i : Fin 3) : (family D).memberDegree i = 4 := by
  exact derivedTensorFamily_memberDegree _ _ _ i

/-- **The actual three-member source family in §3.2 has degree exactly four.** -/
@[simp] theorem family_degree : (family D).degree = 4 := by
  exact derivedTensorFamily_degree _ _ _

/-- **Inverse recovery of the source's projector `π₀` from its §3.2 tensor.** -/
@[simp] theorem projectorCarrierToMixedTensorEquiv_symm_projectorTensor :
    (projectorCarrierToMixedTensorEquiv R M).symm (projectorTensor D) = D.projector := by
  exact (projectorCarrierToMixedTensorEquiv R M).symm_apply_apply _

/-- **Inverse recovery of the source's Killing operator `B` from its §3.2 tensor.** -/
@[simp] theorem killingCarrierToMixedTensorEquiv_symm_killingTensor :
    (killingCarrierToMixedTensorEquiv R M).symm (killingTensor D) = D.B := by
  exact (killingCarrierToMixedTensorEquiv R M).symm_apply_apply _

/-- **Inverse recovery of the source's inverse Killing operator `B*` from its
§3.2 tensor.** -/
@[simp] theorem inverseKillingCarrierToMixedTensorEquiv_symm_inverseKillingTensor :
    (inverseKillingCarrierToMixedTensorEquiv R M).symm (inverseKillingTensor D) = D.Bstar := by
  exact (inverseKillingCarrierToMixedTensorEquiv R M).symm_apply_apply _

end DerivedOperatorMixedTensors
