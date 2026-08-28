import Mathlib

/-!
# Pinned tensor-power API audit

1. `TensorPower k n M` is reducibly `PiTensorProduct k (fun (_ : Fin n) => M)`.
2. The pinned API has `PiTensorProduct.induction_on`, but the direct finite-slot
   representation makes recursion unnecessary.
3. A slot action is `PiTensorProduct.map (fun i => if i = r then X else id)`;
   the infinitesimal action is its sum over `r : Fin n`.
4. `PiTensorProduct.map_tprod` proves the pure-tensor formula.
5. `X.dualMap` is contravariant: for `X : M →ₗ M`, it maps a functional `l` to
   `l.comp X`.
6. The contragredient action is the negative of this composite, pointwise
   `l ↦ (m ↦ -l (X m))`.
7. The slot-map sum is linear in `X`, hence directly defines a linear map into
   `Module.End`.
8. `PiTensorProduct`, `TensorProduct.map/lift`, and linear maps support unequal
   scalar, module, and target universes; regression examples in the verified
   module use distinct universe parameters.

`PiTensorProduct.map (fun _ => X)` applies `X` in every slot and is not the
infinitesimal action.
-/

#check TensorPower
#check PiTensorProduct.induction_on
#check PiTensorProduct.tprod
#check PiTensorProduct.map
#check PiTensorProduct.map_tprod
#check TensorProduct.map
#check TensorProduct.lift
#check TensorProduct.map_tmul
#check LinearMap.dualMap
#check Neg.neg
#check HAdd.hAdd
#check LinearMap.comp
#check LinearMap.llcomp
#check LinearMap.llcomp_apply
#check LinearMap.flip
#check Function.curry
#check Function.uncurry
#check LinearMap.pi
#check Finset.sum
#check Finsupp
#check PiTensorProduct
