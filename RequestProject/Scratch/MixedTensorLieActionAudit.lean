import Mathlib

/-!
# Pinned mixed-tensor Lie API audit

This file checks the exact API used to restore the Lie structure in the source's
infinitesimal tensor stabilizers.

Answers:
1. `Module.End k M` receives `LieRing.ofAssociativeRing` and
   `LieAlgebra.ofAssociativeAlgebra`; its bracket is the associative commutator,
   unfolded by `Ring.lie_def`.
2. A representation is `H →ₗ⁅k⁆ Module.End k M`, namely `LieHom k H (Module.End k M)`.
3. Its underlying linear action is `LieHom.toLinearMap` (also available by coercion).
4. A common annihilator can be built with `LieSubalgebra.mk` from its common-kernel
   `Submodule`, proving `lie_mem'` from the action's bracket formula.  `LieHom.ker`
   instead produces a `LieIdeal` when the family can be packaged as one Lie hom.
5. `PiTensorProduct.ext` is the direct extensionality principle on pure tensors;
   `PiTensorProduct.induction_on` is convenient for application equalities.
6. For slot insertions, bracket compatibility reduces to the same-slot
   commutator identity and commutation of distinct-slot operators.
7. `LieSubalgebra.toSubmodule` is the exact underlying submodule projection;
   membership coercions are definitionally compatible.  `LieSubalgebra.comap`
   and `.map` transport along `LieHom`s.

The requested names `LinearMap.commutator`, `LieModule.of`, and `lie_apply` are
not declarations in this pinned library.  Their roles are served respectively
by the endomorphism Lie bracket plus `Ring.lie_def`, direct construction of the
relevant action/representation, and ordinary function application after
unfolding the bracket.
-/

#check LieRing
#check LieAlgebra
#check LieModule
#check LieHom
#check LieSubalgebra
#check LieSubmodule
#check Module.End
#check Ring.lie_def
#check LieModule.toEnd
#check LieHom.ker
#check LieSubalgebra.toSubmodule
#check LieSubalgebra.comap
#check LieSubalgebra.map
#check lie_skew
#check lie_jacobi
#check LieHom.toLinearMap
#check LieHom.map_lie
#check PiTensorProduct.ext
#check PiTensorProduct.induction_on

-- (Mathlib v4.31.0) the commutator Lie structure on an associative algebra is no longer a
-- global instance; it is enabled here locally, as Mathlib itself does.
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

example {k M : Type*} [Field k] [AddCommGroup M] [Module k M] :
    LieRing (Module.End k M) := inferInstance

example {k M : Type*} [Field k] [AddCommGroup M] [Module k M] :
    LieAlgebra k (Module.End k M) := inferInstance

example {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (X Y : Module.End k M) (m : M) :
    ⁅X, Y⁆ m = X (Y m) - Y (X m) := by
  rfl
