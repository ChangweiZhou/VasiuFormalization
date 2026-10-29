import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ext

/-!
# The pairing map of a bilinear form

This module contains a single genuine Mathlib-level definition used by the
blueprint layer: the linear map `x ↦ b x` from a module into its `R`-linear
dual induced by a bilinear form `b`.  Vasiu's *perfect* forms are exactly those
for which this map is an isomorphism (Vasiu, `math/0307098`, §2.1).

This file contains **no** proxy semantics: it does not attempt to define any of
Vasiu's Shimura-theoretic notions.  It sits at the bottom of the dependency
order

```text
Mathlib → Concrete → Conditional adapter → Moonen blueprint
```

and imports only Mathlib.
-/

namespace VasiuICM

/-- The linear map `x ↦ b x` associated with a bilinear form.  Vasiu
(`math/0307098`, §2.1) calls `b` *perfect* exactly when this map is an
isomorphism from `M` onto its dual `M*`.

Note that `LinearMap.BilinForm R M` is by definition `M →ₗ[R] M →ₗ[R] R`, so
this map is `b` itself; the abbreviation exists to make the source
formulation ("the induced map into the dual") visible in statements. -/
def alternatingPairingMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : LinearMap.BilinForm R M) : M →ₗ[R] Module.Dual R M where
  toFun x := b x
  map_add' x y := by ext z; simp
  map_smul' r x := by ext z; simp

@[simp] theorem alternatingPairingMap_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : LinearMap.BilinForm R M) (x y : M) :
    alternatingPairingMap b x y = b x y := rfl

end VasiuICM

#print axioms VasiuICM.alternatingPairingMap
#print axioms VasiuICM.alternatingPairingMap_apply
