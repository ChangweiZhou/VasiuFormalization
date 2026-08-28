import RequestProject.Verified.FiniteFreeHomTensor
import RequestProject.Verified.HomInfinitesimalAction
import RequestProject.Verified.TensorPowerInfinitesimalAction

/-!
# Equivariance of the finite-free Hom--tensor carrier

This proves the generic Hom--tensor action compatibility used for all three operators
`π₀`, `B`, and `B*` in §3.2 of `Vasiu_integral_models_streamlined.tex`.
-/

open TensorProduct

universe uK uH uU uV
variable (k : Type uK) [CommRing k]
variable (H : Type uH) [AddCommGroup H] [Module k H]
variable (U : Type uU) [AddCommGroup U] [Module k U]
variable (V : Type uV) [AddCommGroup V] [Module k V]

/-- **Tensor-side action corresponding to the natural Hom action in §3.2.** -/
noncomputable def homTensorInfinitesimalAction
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V) :
    H →ₗ[k] Module.End k (TensorProduct k V (Module.Dual k U)) :=
  (LinearMap.rTensorHom (Module.Dual k U)).comp rhoV +
    (LinearMap.lTensorHom V).comp
      ((VasiuICM.dualInfinitesimalAction (k := k) (M := U)).comp rhoU)

/-- Pure-tensor formula for the tensor-side Hom action in §3.2. -/
@[simp] theorem homTensorInfinitesimalAction_tmul
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V)
    (X : H) (v : V) (l : Module.Dual k U) :
    homTensorInfinitesimalAction k H U V rhoU rhoV X (v ⊗ₜ[k] l) =
      rhoV X v ⊗ₜ[k] l + v ⊗ₜ[k] (-(rhoU X).dualMap) l := by
  rfl

variable [Module.Free k U] [Module.Finite k U]

/-- **Generic Hom--tensor equivariance required in §3.2.**  The canonical
finite-free carrier intertwines the factorwise tensor action with the natural
commutator action on `Hom(U,V)`. -/
theorem finiteFreeHomTensorEquiv_action_compatible
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V)
    (X : H) (z : TensorProduct k V (Module.Dual k U)) :
    finiteFreeHomTensorEquiv k U V
        (homTensorInfinitesimalAction k H U V rhoU rhoV X z) =
      homInfinitesimalAction k H U V rhoU rhoV X
        (finiteFreeHomTensorEquiv k U V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v l =>
      apply LinearMap.ext
      intro u
      simp [sub_eq_add_neg]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      exact (map_add _ _ _).symm

/-- Inverse orientation of the generic Hom--tensor equivariance in §3.2. -/
theorem finiteFreeHomTensorEquiv_symm_action_compatible
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V)
    (X : H) (f : U →ₗ[k] V) :
    (finiteFreeHomTensorEquiv k U V).symm
        (homInfinitesimalAction k H U V rhoU rhoV X f) =
      homTensorInfinitesimalAction k H U V rhoU rhoV X
        ((finiteFreeHomTensorEquiv k U V).symm f) := by
  apply (finiteFreeHomTensorEquiv k U V).injective
  rw [finiteFreeHomTensorEquiv_action_compatible,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
