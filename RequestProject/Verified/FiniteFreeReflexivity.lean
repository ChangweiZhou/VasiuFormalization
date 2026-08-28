import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Canonical finite-free reflexivity

This file supplies the canonical `U ≃ U**` bridge required by the source's
operator-carrier construction.  The map is evaluation and is basis-independent.
-/

universe uR uU uV

variable (R : Type uR) (U : Type uU)
variable [CommRing R] [AddCommGroup U] [Module R U]

/-- **Canonical double-dual evaluation map for the source's tensor bridge.** -/
noncomputable def toDoubleDual : U →ₗ[R] Module.Dual R (Module.Dual R U) :=
  Module.Dual.eval R U

/-- **Evaluation formula for the source's canonical double-dual map.** -/
@[simp]
theorem toDoubleDual_apply (u : U) (l : Module.Dual R U) :
    toDoubleDual R U u l = l u := by
  rfl

variable [Module.Free R U] [Module.Finite R U]

/-- **Canonical finite-free reflexivity equivalence used by the source's carriers.**
Its underlying map is evaluation; finite freeness supplies only bijectivity. -/
noncomputable def finiteFreeReflexivityEquiv :
    U ≃ₗ[R] Module.Dual R (Module.Dual R U) :=
  Module.evalEquiv R U

/-- **Canonicity statement for the source's finite-free reflexivity equivalence.** -/
@[simp]
theorem finiteFreeReflexivityEquiv_toLinearMap :
    (finiteFreeReflexivityEquiv R U).toLinearMap = toDoubleDual R U := by
  exact Module.evalEquiv_toLinearMap R U

/-- **Naturality of finite-free reflexivity used in the source's duality bridge.**
Evaluation commutes with a linear equivalence and its twice-dual map. -/
theorem finiteFreeReflexivity_natural
    {V : Type uV} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V]
    (e : U ≃ₗ[R] V) (u : U) :
    e.dualMap.dualMap (finiteFreeReflexivityEquiv R U u) =
      finiteFreeReflexivityEquiv R V (e u) := by
  apply LinearMap.ext
  intro l
  rfl
