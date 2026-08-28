import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Completed adjacent base change (new-prompt §7)

This file provides the standard, reusable base-change construction requested in
new-prompt §7: for a base algebra map `R₀ → R` (the completion map of the
completed strictly henselian local base of `CompletedLocalBase.lean`) and a
module-finite `R₀`-algebra `C` (the verified adjacent base-changed algebra
`C_{i+1}`), the completed adjacent algebra is

```
Ĉ_{i+1} = R ⊗_{R₀} C_{i+1}
```

as an `R`-algebra.  Its module-finiteness over `R` is `Module.Finite.baseChange`
(a Mathlib instance), and the completed section arises from the tensor-product
universal property applied to the compatible maps `R → V` and `C → V`.

Everything here is standard commutative algebra (tensor base change), stated
abstractly in the base map `R₀ → R` so it can be instantiated once the completed
local base `R` is available.  It contains no étaleness or Vasiu-specific claim.
-/

namespace VasiuICM.Conditional

open scoped TensorProduct

variable (R₀ R C : Type*) [CommRing R₀] [CommRing R] [CommRing C]
  [Algebra R₀ R] [Algebra R₀ C]

/-- **New-prompt §7: the completed adjacent base change** `Ĉ = R ⊗_{R₀} C`, viewed
as an `R`-algebra.  Instantiated with `R₀ = R_i`, `R` the completed strictly
henselian local base, and `C = C_{i+1}` it is `Ĉ_{i+1}`. -/
abbrev CompletedBaseChange : Type _ := TensorProduct R₀ R C

/-- **New-prompt §7: `Ĉ` is module-finite over `R` whenever `C` is module-finite
over `R₀`.**  This is base change of module-finiteness (`Module.Finite.baseChange`). -/
theorem completedBaseChange_moduleFinite [Module.Finite R₀ C] :
    Module.Finite R (CompletedBaseChange R₀ R C) :=
  inferInstance

/-- **New-prompt §7/§8: the completed section** `Ĉ = R ⊗_{R₀} C →ₐ[R₀] V`, built
from compatible `R₀`-algebra maps `R →ₐ[R₀] V` (the completed evaluation) and
`C →ₐ[R₀] V` (the section on the finite algebra) via the tensor-product universal
property. -/
noncomputable def completedBaseChangeSection {V : Type*} [CommRing V] [Algebra R₀ V]
    (fR : R →ₐ[R₀] V) (gC : C →ₐ[R₀] V) : CompletedBaseChange R₀ R C →ₐ[R₀] V :=
  Algebra.TensorProduct.productMap fR gC

@[simp]
theorem completedBaseChangeSection_tmul {V : Type*} [CommRing V] [Algebra R₀ V]
    (fR : R →ₐ[R₀] V) (gC : C →ₐ[R₀] V) (r : R) (c : C) :
    completedBaseChangeSection R₀ R C fR gC (r ⊗ₜ[R₀] c) = fR r * gC c := by
  simp [completedBaseChangeSection]

/-- The completed section restricted to the base factor `R` (pure tensors `r ⊗ 1`)
recovers the completed evaluation `fR`. -/
@[simp]
theorem completedBaseChangeSection_tmul_one {V : Type*} [CommRing V] [Algebra R₀ V]
    (fR : R →ₐ[R₀] V) (gC : C →ₐ[R₀] V) (r : R) :
    completedBaseChangeSection R₀ R C fR gC (r ⊗ₜ[R₀] 1) = fR r := by
  simp

/-- The completed section restricted to the finite factor `C` (pure tensors
`1 ⊗ c`) recovers the section `gC`. -/
@[simp]
theorem completedBaseChangeSection_one_tmul {V : Type*} [CommRing V] [Algebra R₀ V]
    (fR : R →ₐ[R₀] V) (gC : C →ₐ[R₀] V) (c : C) :
    completedBaseChangeSection R₀ R C fR gC (1 ⊗ₜ[R₀] c) = gC c := by
  simp

end VasiuICM.Conditional
