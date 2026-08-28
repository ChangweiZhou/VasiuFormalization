import RequestProject.Verified.FiniteFreeHomTensor
import RequestProject.Verified.FiniteFreeReflexivity
import RequestProject.Verified.FiniteFreeTensorDual

/-!
# Canonical finite-free endomorphism tensor carriers

This file specializes the source's finite-free Hom--tensor bridge to `End(M)` and
identifies `End(M)*` with `M* ⊗ M`.  This is only a carrier identification: it is
not the source's trace pairing.
-/

open TensorProduct

universe uR uM

variable (R : Type uR) (M : Type uM)
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]

/-- **Canonical tensor carrier for endomorphisms in the source's bridge.** -/
noncomputable def endomorphismTensorEquiv :
    TensorProduct R M (Module.Dual R M) ≃ₗ[R] Module.End R M :=
  finiteFreeHomTensorEquiv R M M

/-- **Inverse canonical endomorphism carrier used for the source's operators.** -/
noncomputable def endomorphismToTensorEquiv :
    Module.End R M ≃ₗ[R] TensorProduct R M (Module.Dual R M) :=
  (endomorphismTensorEquiv R M).symm

/-- **Rank-one evaluation formula for the source's endomorphism tensor carrier.** -/
@[simp]
theorem endomorphismTensorEquiv_tmul_apply
    (m : M) (l : Module.Dual R M) (x : M) :
    endomorphismTensorEquiv R M (m ⊗ₜ[R] l) x = l x • m := by
  rfl

/-- **Inverse-on-rank-one formula for the source's endomorphism carrier.** -/
@[simp]
theorem endomorphismToTensorEquiv_rankOne (m : M) (l : Module.Dual R M) :
    endomorphismToTensorEquiv R M
      (rankOneLinearMap R M M (m ⊗ₜ[R] l)) = m ⊗ₜ[R] l := by
  exact (endomorphismTensorEquiv R M).symm_apply_apply _

/-- **Canonical carrier equivalence `End(M)* ≃ M* ⊗ M` for the source's bridge.**
It is obtained by dualizing the canonical endomorphism carrier, applying finite-free
tensor duality, and replacing `M**` by `M` through evaluation.  No trace pairing
is used. -/
noncomputable def dualEndomorphismTensorEquiv :
    Module.Dual R (Module.End R M) ≃ₗ[R]
      TensorProduct R (Module.Dual R M) M :=
  (endomorphismTensorEquiv R M).dualMap |>.trans
    (finiteFreeDualTensorEquiv R M (Module.Dual R M)) |>.trans
    (TensorProduct.congr (LinearEquiv.refl R (Module.Dual R M))
      (finiteFreeReflexivityEquiv R M).symm)

/-- **Evaluation characterization of the source's dual-endomorphism carrier.**
After returning the `M` factor to `M**`, contraction against `m ⊗ λ` equals
application of the original functional to the corresponding rank-one endomorphism. -/
theorem dualEndomorphismTensorEquiv_evaluation
    (phi : Module.Dual R (Module.End R M)) (m : M) (l : Module.Dual R M) :
    finiteFreeTensorDualEquiv R M (Module.Dual R M)
        ((TensorProduct.congr (LinearEquiv.refl R (Module.Dual R M))
          (finiteFreeReflexivityEquiv R M))
          (dualEndomorphismTensorEquiv R M phi))
        (m ⊗ₜ[R] l) =
      phi (endomorphismTensorEquiv R M (m ⊗ₜ[R] l)) := by
  let x := (finiteFreeTensorDualEquiv R M (Module.Dual R M)).symm
    ((endomorphismTensorEquiv R M).dualMap phi)
  have hcancel :
      (TensorProduct.congr (LinearEquiv.refl R (Module.Dual R M))
        (finiteFreeReflexivityEquiv R M))
        ((TensorProduct.congr (LinearEquiv.refl R (Module.Dual R M))
          (finiteFreeReflexivityEquiv R M).symm) x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp [hx, hy]
  simp only [dualEndomorphismTensorEquiv, finiteFreeDualTensorEquiv,
    LinearEquiv.trans_apply]
  rw [hcancel, LinearEquiv.apply_symm_apply]
  rfl
