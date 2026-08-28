import RequestProject.Conditional.AE3PiLocalizationBase
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The source-exact module base-change spine of Vasiu §4.3.6(3)

This module is Prompt 3 of the Target-O architecture inversion.  It puts the
module over the correct integral base and constructs every later incarnation
by extension of scalars:

```text
M₀  free finite over R₀
│
├── M       := R ⊗[R₀] M₀
├── M₀[1/π] := R₀[1/π] ⊗[R₀] M₀
└── M[1/π]  := R[1/π] ⊗[R] M
```

The canonical equivalence between the two routes to `R[1/π]` is built from
`TensorProduct.AlgebraTensorModule.cancelBaseChange`.  Endomorphisms (in
particular the projectors used later in AE.3) are transported with
`LinearMap.baseChange`; preservation of idempotence and compatibility with
iterated base change are theorems.  There is no independently supplied module
`M`, no decorative proposition asserting that it is a scalar extension, and
no fraction-field layer.
-/

namespace VasiuICM

universe u u₀ uR uM

namespace ModuleBaseChange

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase

variable (R₀ : Type u₀) [CommRing R₀]
variable (R : Type uR) [CommRing R] [Algebra R₀ R]
variable (M₀ : Type uM) [AddCommGroup M₀] [Module R₀ M₀]

/-! ## 1. Integral extension of scalars -/

/-- **`M := R ⊗[R₀] M₀`.**  The ambient module is a construction from the
integral module, not an independent carrier accompanied by a compatibility
proposition. -/
abbrev BaseChangedModule : Type (max uR uM) := TensorProduct R₀ R M₀

/-- The canonical `R₀`-linear map `M₀ → M`, `m ↦ 1 ⊗ m`. -/
def toBaseChangedModule : M₀ →ₗ[R₀] BaseChangedModule R₀ R M₀ :=
  TensorProduct.mk R₀ R M₀ 1

@[simp]
theorem toBaseChangedModule_apply (m : M₀) :
    toBaseChangedModule R₀ R M₀ m = 1 ⊗ₜ[R₀] m := rfl

/-- Freeness of `M` over `R` is derived from freeness of `M₀` over `R₀`. -/
theorem baseChangedModule_free [Module.Free R₀ M₀] :
    Module.Free R (BaseChangedModule R₀ R M₀) := inferInstance

/-- Finite generation of `M` over `R` is derived from finite generation of
`M₀` over `R₀`. -/
theorem baseChangedModule_finite [Module.Finite R₀ M₀] :
    Module.Finite R (BaseChangedModule R₀ R M₀) := inferInstance

/-! ## 2. Localization of the two module layers -/

variable (O : Type u) [CommRing O] (π : O)
variable [Algebra O R₀] [Algebra O R] [IsScalarTower O R₀ R]

/-- **`M₀[1/π] := R₀[1/π] ⊗[R₀] M₀`.** -/
abbrev R0PiLocalizedModule : Type (max u₀ uM) :=
  TensorProduct R₀ (R0PiLocalization O π R₀) M₀

/-- **`M[1/π] := R[1/π] ⊗[R] M`.** -/
abbrev RPiLocalizedModule : Type (max uR uM) :=
  TensorProduct R (RPiLocalization O π R) (BaseChangedModule R₀ R M₀)

/-- The canonical map `M₀ → M₀[1/π]`. -/
def toR0PiLocalizedModule : M₀ →ₗ[R₀] R0PiLocalizedModule R₀ M₀ O π :=
  TensorProduct.mk R₀ (R0PiLocalization O π R₀) M₀ 1

@[simp]
theorem toR0PiLocalizedModule_apply (m : M₀) :
    toR0PiLocalizedModule R₀ M₀ O π m = 1 ⊗ₜ[R₀] m := rfl

/-- `M₀[1/π]` remains free over `R₀[1/π]`. -/
theorem r0PiLocalizedModule_free [Module.Free R₀ M₀] :
    Module.Free (R0PiLocalization O π R₀) (R0PiLocalizedModule R₀ M₀ O π) :=
  inferInstance

/-- `M₀[1/π]` remains finite over `R₀[1/π]`. -/
theorem r0PiLocalizedModule_finite [Module.Finite R₀ M₀] :
    Module.Finite (R0PiLocalization O π R₀) (R0PiLocalizedModule R₀ M₀ O π) :=
  inferInstance

omit [Algebra O R₀] [IsScalarTower O R₀ R] in
/-- `M[1/π]` remains free over `R[1/π]`, with no separate hypothesis on `M`. -/
theorem rPiLocalizedModule_free [Module.Free R₀ M₀] :
    Module.Free (RPiLocalization O π R) (RPiLocalizedModule R₀ R M₀ O π) :=
  inferInstance

omit [Algebra O R₀] [IsScalarTower O R₀ R] in
/-- `M[1/π]` remains finite over `R[1/π]`, with no separate hypothesis on `M`. -/
theorem rPiLocalizedModule_finite [Module.Finite R₀ M₀] :
    Module.Finite (RPiLocalization O π R) (RPiLocalizedModule R₀ R M₀ O π) :=
  inferInstance

/-- The canonical equivalence between the two localization routes

```text
R[1/π] ⊗[R₀[1/π]] M₀[1/π]  ≃  M[1/π].
```

Both sides are reduced canonically to `R[1/π] ⊗[R₀] M₀`; no equivalence is
supplied by the caller. -/
noncomputable def localizedBaseChangeEquiv :
    TensorProduct (R0PiLocalization O π R₀) (RPiLocalization O π R)
        (R0PiLocalizedModule R₀ M₀ O π)
      ≃ₗ[RPiLocalization O π R]
    RPiLocalizedModule R₀ R M₀ O π :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange R₀
      (R0PiLocalization O π R₀) (RPiLocalization O π R)
      (RPiLocalization O π R) M₀ ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R
      (RPiLocalization O π R) (RPiLocalization O π R) M₀).symm

@[simp]
theorem localizedBaseChangeEquiv_tmul (b : RPiLocalization O π R)
    (a : R0PiLocalization O π R₀) (m : M₀) :
    localizedBaseChangeEquiv R₀ R M₀ O π
        (b ⊗ₜ[R0PiLocalization O π R₀] (a ⊗ₜ[R₀] m)) =
      (a • b) ⊗ₜ[R] (1 ⊗ₜ[R₀] m) := rfl

/-! ## 3. Canonical transport of projectors -/

/-- Extension of an `R₀`-endomorphism of `M₀` to the constructed `R`-module
`M`. -/
noncomputable def baseChangedEndomorphism (p : Module.End R₀ M₀) :
    Module.End R (BaseChangedModule R₀ R M₀) :=
  p.baseChange R

@[simp]
theorem baseChangedEndomorphism_tmul (p : Module.End R₀ M₀) (r : R) (m : M₀) :
    baseChangedEndomorphism R₀ R M₀ p (r ⊗ₜ[R₀] m) = r ⊗ₜ[R₀] p m := rfl

/-- Base change preserves projector idempotence. -/
theorem baseChangedEndomorphism_idempotent (p : Module.End R₀ M₀)
    (hp : p * p = p) :
    baseChangedEndomorphism R₀ R M₀ p * baseChangedEndomorphism R₀ R M₀ p =
      baseChangedEndomorphism R₀ R M₀ p := by
  change p.baseChange R * p.baseChange R = p.baseChange R
  rw [← LinearMap.baseChange_mul, hp]

/-- Extension of the transported endomorphism from `M` to `M[1/π]`. -/
noncomputable def rPiLocalizedEndomorphism (p : Module.End R₀ M₀) :
    Module.End (RPiLocalization O π R) (RPiLocalizedModule R₀ R M₀ O π) :=
  (baseChangedEndomorphism R₀ R M₀ p).baseChange (RPiLocalization O π R)

/-- Direct extension of an `R₀`-endomorphism to
`R[1/π] ⊗[R₀] M₀`.  This is the common comparison object for the two iterated
base-change routes. -/
noncomputable def directlyLocalizedEndomorphism (p : Module.End R₀ M₀) :
    Module.End (RPiLocalization O π R)
      (TensorProduct R₀ (RPiLocalization O π R) M₀) :=
  p.baseChange (RPiLocalization O π R)

omit [Algebra O R₀] [IsScalarTower O R₀ R] in
/-- Projector transport through `R₀ → R → R[1/π]` is conjugate, by the
canonical tensor cancellation equivalence, to direct transport through
`R₀ → R[1/π]`.  This is the non-decorative compatibility needed by later
projector arguments. -/
theorem rPiLocalizedEndomorphism_eq_conjugation (p : Module.End R₀ M₀) :
    rPiLocalizedEndomorphism R₀ R M₀ O π p =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R
          (RPiLocalization O π R) (RPiLocalization O π R) M₀).symm.toLinearMap ∘ₗ
        directlyLocalizedEndomorphism R₀ R M₀ O π p ∘ₗ
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R
            (RPiLocalization O π R) (RPiLocalization O π R) M₀).toLinearMap :=
  LinearMap.baseChange_baseChange p

omit [Algebra O R₀] [IsScalarTower O R₀ R] in
/-- The localized transport of an idempotent is again idempotent. -/
theorem rPiLocalizedEndomorphism_idempotent (p : Module.End R₀ M₀)
    (hp : p * p = p) :
    rPiLocalizedEndomorphism R₀ R M₀ O π p *
        rPiLocalizedEndomorphism R₀ R M₀ O π p =
      rPiLocalizedEndomorphism R₀ R M₀ O π p := by
  change (p.baseChange R).baseChange (RPiLocalization O π R) *
      (p.baseChange R).baseChange (RPiLocalization O π R) =
    (p.baseChange R).baseChange (RPiLocalization O π R)
  rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, hp]

end ModuleBaseChange

end VasiuICM
