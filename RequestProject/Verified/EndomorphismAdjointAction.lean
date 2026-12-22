import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.GroupTheory.MonoidLocalization.Basic

/-!
# Adjoint action on endomorphisms

This file formalizes the adjoint and negative dual-adjoint actions used for the
operators `π₀`, `B`, and `B*` in §3.2 of `Vasiu_integral_models_streamlined.tex`.
No finite-dimensional hypothesis is used.
-/

universe uK uM

variable (k : Type uK) (M : Type uM)
variable [CommRing k] [AddCommGroup M] [Module k M]

/-- **Adjoint action appearing in §3.2.**  It sends `X,T` to `X ∘ T - T ∘ X`. -/
noncomputable def endomorphismAdjointAction :
    Module.End k M →ₗ[k] Module.End k (Module.End k M) where
  toFun X :=
    { toFun := fun T => X.comp T - T.comp X
      map_add' := by intro A B; ext m; simp; abel
      map_smul' := by intro c A; ext m; simp [smul_sub] }
  map_add' := by intro X Y; ext T m; simp; abel
  map_smul' := by
    intro c X
    ext T m
    change (c • X) (T m) - T ((c • X) m) = c • (X (T m) - T (X m))
    simp [smul_sub]

/-- Evaluation formula for the adjoint action in §3.2. -/
@[simp] theorem endomorphismAdjointAction_apply (X T : Module.End k M) :
    endomorphismAdjointAction k M X T = X.comp T - T.comp X := by
  rfl

/-- The adjoint action in §3.2 is the endomorphism Lie bracket. -/
theorem endomorphismAdjointAction_eq_lie (X T : Module.End k M) :
    endomorphismAdjointAction k M X T = ⁅X, T⁆ := by
  rfl

/-- The adjoint action in §3.2 preserves Lie brackets. -/
theorem endomorphismAdjointAction_lie (X Y : Module.End k M) :
    endomorphismAdjointAction k M ⁅X, Y⁆ =
      ⁅endomorphismAdjointAction k M X, endomorphismAdjointAction k M Y⁆ := by
  ext T m
  change (X.comp Y - Y.comp X) (T m) -
      T ((X.comp Y - Y.comp X) m) =
    (endomorphismAdjointAction k M X)
        ((endomorphismAdjointAction k M Y) T) m -
      (endomorphismAdjointAction k M Y)
        ((endomorphismAdjointAction k M X) T) m
  simp only [endomorphismAdjointAction_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, map_sub]
  abel

/-- **Negative dual adjoint action in §3.2.**  This is the contragredient of
`endomorphismAdjointAction`, including the required minus sign. -/
noncomputable def dualEndomorphismAdjointAction :
    Module.End k M →ₗ[k]
      Module.End k (Module.Dual k (Module.End k M)) where
  toFun X := -(endomorphismAdjointAction k M X).dualMap
  map_add' := by
    intro X Y
    ext phi T
    simp only [map_add, LinearMap.neg_apply, LinearMap.dualMap_apply,
      LinearMap.add_apply]
    abel
  map_smul' := by
    intro c X
    ext phi T
    simp

/-- Evaluation formula for the negative dual adjoint action in §3.2. -/
@[simp] theorem dualEndomorphismAdjointAction_apply_apply
    (X : Module.End k M) (phi : Module.Dual k (Module.End k M))
    (T : Module.End k M) :
    dualEndomorphismAdjointAction k M X phi T =
      -phi (X.comp T - T.comp X) := by
  rfl
-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

