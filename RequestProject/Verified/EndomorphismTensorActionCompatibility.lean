import RequestProject.Verified.FiniteFreeEndomorphismTensor
import RequestProject.Verified.EndomorphismAdjointAction
import RequestProject.Verified.TensorPowerInfinitesimalAction

/-!
# Tensor carriers and adjoint actions

This file proves that the canonical carriers of `End(M)` and `End(M)*` used for
§3.2 of `Vasiu_integral_models_streamlined.tex` intertwine the adjoint and negative
dual-adjoint actions with the factorwise primal/contragredient actions.
-/

open TensorProduct
open VasiuICM

universe uK uM
variable (k : Type uK) (M : Type uM)
variable [CommRing k] [AddCommGroup M] [Module k M]

/-- Two-factor primal/dual action underlying the endomorphism carrier in §3.2. -/
noncomputable def endomorphismTensorInfinitesimalAction :
    Module.End k M →ₗ[k] Module.End k
      (TensorProduct k M (Module.Dual k M)) :=
  LinearMap.rTensorHom (Module.Dual k M) +
    (LinearMap.lTensorHom M).comp dualInfinitesimalAction

/-- Pure-tensor formula for the endomorphism carrier action in §3.2. -/
@[simp] theorem endomorphismTensorInfinitesimalAction_tmul
    (X : Module.End k M) (m : M) (l : Module.Dual k M) :
    endomorphismTensorInfinitesimalAction k M X (m ⊗ₜ[k] l) =
      X m ⊗ₜ[k] l + m ⊗ₜ[k] dualInfinitesimalAction X l := by rfl

variable [Module.Free k M] [Module.Finite k M]

/-- **Equivariance of `M ⊗ M* ≃ End(M)` required in §3.2.** -/
theorem endomorphismTensorEquiv_adjoint (X : Module.End k M)
    (z : TensorProduct k M (Module.Dual k M)) :
    endomorphismTensorEquiv k M
      (endomorphismTensorInfinitesimalAction k M X z) =
    endomorphismAdjointAction k M X (endomorphismTensorEquiv k M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [endomorphismTensorInfinitesimalAction_tmul,
    endomorphismAdjointAction_apply]; ext x; simp [endomorphismTensorEquiv_tmul_apply,
    dualInfinitesimalAction_apply_apply]; abel
  | add x y hx hy => simp [hx, hy]; ext; simp; abel

/-- Inverse orientation of endomorphism-carrier equivariance in §3.2. -/
theorem endomorphismToTensorEquiv_adjoint (X T : Module.End k M) :
    endomorphismToTensorEquiv k M (endomorphismAdjointAction k M X T) =
      endomorphismTensorInfinitesimalAction k M X
        (endomorphismToTensorEquiv k M T) := by
  apply (endomorphismTensorEquiv k M).injective
  rw [endomorphismTensorEquiv_adjoint]
  simp [endomorphismToTensorEquiv]

/-- Two-factor dual/primal action underlying the `End(M)*` carrier in §3.2. -/
noncomputable def dualEndomorphismTensorInfinitesimalAction :
    Module.End k M →ₗ[k] Module.End k
      (TensorProduct k (Module.Dual k M) M) :=
  (LinearMap.rTensorHom M).comp dualInfinitesimalAction +
    LinearMap.lTensorHom (Module.Dual k M)

/-- Pure-tensor formula for the dual-endomorphism carrier action in §3.2. -/
@[simp] theorem dualEndomorphismTensorInfinitesimalAction_tmul
    (X : Module.End k M) (l : Module.Dual k M) (m : M) :
    dualEndomorphismTensorInfinitesimalAction k M X (l ⊗ₜ[k] m) =
      dualInfinitesimalAction X l ⊗ₜ[k] m + l ⊗ₜ[k] X m := by rfl

/-- **Equivariance of `End(M)* ≃ M* ⊗ M` required in §3.2.** -/
theorem dualEndomorphismTensorEquiv_dualAdjoint (X : Module.End k M)
    (phi : Module.Dual k (Module.End k M)) :
    dualEndomorphismTensorEquiv k M
      (dualEndomorphismAdjointAction k M X phi) =
    dualEndomorphismTensorInfinitesimalAction k M X
      (dualEndomorphismTensorEquiv k M phi) := by
  let e := dualEndomorphismTensorEquiv k M
  let e' := e.symm
  suffices ∀ t : TensorProduct k (Module.Dual k M) M, e (dualEndomorphismAdjointAction k M X (e' t)) =
      dualEndomorphismTensorInfinitesimalAction k M X t by
    convert this (e phi) using 1
    rw [LinearEquiv.symm_apply_apply]
  -- e' (l ⊗ₜ m) is the functional T ↦ (l ⊗ₜ m) (endomorphismTensorEquiv k M T)
  have e'_char : ∀ (l : Module.Dual k M) (m : M) (T : Module.End k M),
      (dualEndomorphismTensorEquiv k M).symm (l ⊗ₜ[k] m) T =
      TensorProduct.dualDistrib k M (Module.Dual k M)
        ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k M))
          (finiteFreeReflexivityEquiv k M)) (l ⊗ₜ[k] m))
        ((endomorphismTensorEquiv k M).symm T) := by
    intro l m T
    simp only [dualEndomorphismTensorEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      finiteFreeDualTensorEquiv, finiteFreeTensorDualEquiv, LinearEquiv.symm_symm,
      TensorProduct.congr_symm, LinearEquiv.refl_symm]
    -- Mathlib v4.34: `dualDistribEquiv` is no longer definitionally `dualDistrib`.
    rw [← LinearEquiv.coe_toLinearMap (TensorProduct.dualDistribEquiv k _ _),
      TensorProduct.toLinearMap_dualDistribEquiv]
    rfl
  -- Use the evaluation lemma: finiteFreeTensorDualEquiv k M (Module.Dual k M) (F (e phi)) (m' ⊗ₜ l')
  --                                = phi (endomorphismTensorEquiv k M (m' ⊗ₜ l'))
  -- RHS simplifies to: -l(X m') * l' m + l m' * l'(X m)
  have rhs_simp : ∀ (l : Module.Dual k M) (m : M) (m' : M) (l' : Module.Dual k M),
    (finiteFreeTensorDualEquiv k M (Module.Dual k M)
      ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k M))
        (finiteFreeReflexivityEquiv k M))
        (dualEndomorphismTensorInfinitesimalAction k M X (l ⊗ₜ[k] m)))) (m' ⊗ₜ[k] l') =
    -l (X m') * l' m + l m' * l' (X m) := by
    intro l m m' l'
    simp [dualEndomorphismTensorInfinitesimalAction_tmul, dualInfinitesimalAction,
      finiteFreeReflexivityEquiv, Module.evalEquiv]
  have hXT : ∀ (m' : M) (l' : Module.Dual k M), (endomorphismTensorEquiv k M) (m' ⊗ₜ[k] l') ∘ₗ X =
      endomorphismTensorEquiv k M (m' ⊗ₜ[k] (X.dualMap l')) := by
    intro m' l'
    ext y
    simp [endomorphismTensorEquiv_tmul_apply]
  have hXY : ∀ (m' : M) (l' : Module.Dual k M), X ∘ₗ (endomorphismTensorEquiv k M) (m' ⊗ₜ[k] l') =
      endomorphismTensorEquiv k M (X m' ⊗ₜ[k] l') := by
    intro m' l'
    ext y
    simp [endomorphismTensorEquiv_tmul_apply]
  have h : ∀ (l : Module.Dual k M) (m : M) (m' : M) (l' : Module.Dual k M),
    (dualEndomorphismAdjointAction k M X (e' (l ⊗ₜ[k] m))) (endomorphismTensorEquiv k M (m' ⊗ₜ[k] l')) =
    (finiteFreeTensorDualEquiv k M (Module.Dual k M)
      ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k M))
        (finiteFreeReflexivityEquiv k M))
        (dualEndomorphismTensorInfinitesimalAction k M X (l ⊗ₜ[k] m)))) (m' ⊗ₜ[k] l') := by
    intro l m m' l'
    rw [rhs_simp l m m' l']
    rw [dualEndomorphismAdjointAction_apply_apply]
    rw [hXY, hXT]
    simp only [map_sub]
    rw [e'_char, e'_char]
    simp [finiteFreeReflexivityEquiv]
    ring
  -- Prove fun_eq for all pure tensors first (outside the main induction)
  have fun_eq : ∀ (l : Module.Dual k M) (m : M),
    (dualEndomorphismAdjointAction k M) X ((dualEndomorphismTensorEquiv k M).symm (l ⊗ₜ[k] m)) =
    ((dualEndomorphismTensorEquiv k M).symm ((dualEndomorphismTensorInfinitesimalAction k M) X (l ⊗ₜ[k] m))) := by
    intro l m
    -- Both sides are linear functionals; show they agree on a spanning set
    apply LinearMap.ext
    intro T
    -- Any T is in the image of endomorphismTensorEquiv
    obtain ⟨s', rfl⟩ := (endomorphismTensorEquiv k M).surjective T
    -- Now prove by induction on s'
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | tmul m' l' =>
        rw [h l m m' l']
        -- The LHS equals -l (X m') * l' m + l m' * l' (X m) by rhs_simp
        rw [rhs_simp l m m' l']
        -- Now show RHS equals the same
        have deq : dualEndomorphismTensorInfinitesimalAction k M X (l ⊗ₜ[k] m) =
            (dualInfinitesimalAction X) l ⊗ₜ[k] m + l ⊗ₜ[k] X m := dualEndomorphismTensorInfinitesimalAction_tmul k M X l m
        simp only [deq, LinearMap.map_add]
        have eq1 : (e' ((dualInfinitesimalAction X) l ⊗ₜ[k] m)) ((endomorphismTensorEquiv k M) (m' ⊗ₜ[k] l')) =
            (dualInfinitesimalAction X l) m' * l' m := by
          rw [e'_char]
          rw [LinearEquiv.symm_apply_apply]
          rfl
        have eq2 : (e' (l ⊗ₜ[k] X m)) ((endomorphismTensorEquiv k M) (m' ⊗ₜ[k] l')) = l m' * l' (X m) := by
          rw [e'_char]
          rw [LinearEquiv.symm_apply_apply]
          rfl
        rw [LinearEquiv.map_add, LinearMap.add_apply, eq1, eq2, dualInfinitesimalAction_apply_apply]
    | add x y hx hy =>
        rw [map_add (endomorphismTensorEquiv k M)]
        have hf : ∀ a b, (((dualEndomorphismAdjointAction k M) X) ((dualEndomorphismTensorEquiv k M).symm (l ⊗ₜ[k] m))) (a + b) =
            (((dualEndomorphismAdjointAction k M) X) ((dualEndomorphismTensorEquiv k M).symm (l ⊗ₜ[k] m))) a +
            (((dualEndomorphismAdjointAction k M) X) ((dualEndomorphismTensorEquiv k M).symm (l ⊗ₜ[k] m))) b :=
          fun a b => LinearMap.map_add _ a b
        have hg : ∀ a b, ((dualEndomorphismTensorEquiv k M).symm (((dualEndomorphismTensorInfinitesimalAction k M) X) (l ⊗ₜ[k] m))) (a + b) =
            ((dualEndomorphismTensorEquiv k M).symm (((dualEndomorphismTensorInfinitesimalAction k M) X) (l ⊗ₜ[k] m))) a +
            ((dualEndomorphismTensorEquiv k M).symm (((dualEndomorphismTensorInfinitesimalAction k M) X) (l ⊗ₜ[k] m))) b :=
          fun a b => LinearMap.map_add _ a b
        rw [hf, hg, hx, hy]
  -- Now use h to conclude equality
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul l m =>
      simp only [dualEndomorphismTensorInfinitesimalAction_tmul]
      rw [← dualEndomorphismTensorInfinitesimalAction_tmul]
      rw [fun_eq l m]
      exact LinearEquiv.apply_symm_apply e _
  | add x y hx hy =>
      rw [LinearEquiv.map_add]
      simp only [LinearMap.map_add]
      rw [show (((dualEndomorphismAdjointAction k M) X) (e' x)) +
          (((dualEndomorphismAdjointAction k M) X) (e' y)) =
          ((dualEndomorphismAdjointAction k M) X) (e' x + e' y) by
          rw [LinearMap.map_add]]
      rw [show e' x + e' y = e' (x + y) by rw [LinearEquiv.map_add]]
      simp [hx, hy]
