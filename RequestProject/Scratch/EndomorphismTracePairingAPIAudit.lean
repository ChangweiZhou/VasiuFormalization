import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Pinned API audit for the endomorphism trace pairing

Answers for the pinned Mathlib version:

1. `LinearMap.trace R M : Module.End R M →ₗ[R] R` is canonical. Its definition
   is available generally; the finite-free hypotheses are used to identify it
   with matrix trace and prove perfectness.
2. `LinearMap.trace_eq_matrix_trace` identifies it with matrix trace in a
   finite basis.
3. `LinearMap.trace_mul_comm` proves cyclic symmetry; `Matrix.trace_mul_comm`
   is its matrix counterpart.
4. No existing perfect trace-pairing equivalence on `Module.End` was found.
5. `(LinearMap.toMatrixAlgEquiv b).toLinearEquiv` is the clean based linear
   equivalence. `LinearMap.toMatrixAlgEquiv_comp` records multiplication.
6. `Matrix.single`, `Matrix.trace_single_mul`, and `Matrix.stdBasis` support the
   matrix-unit inverse `f ↦ fun i j => f (Matrix.single j i 1)`.
7. The final construction can and does use canonical `LinearMap.trace`; a basis
   is chosen only inside the bijectivity proof.
8. The basis index has an independent universe. `Module.Free.chooseBasis`
   supplies `Module.Free.ChooseBasisIndex R M`; `Module.Finite` gives it a
   `Finite` instance, converted locally to `Fintype` by `Fintype.ofFinite`.

Unavailable names explicitly checked: `Matrix.stdBasisMatrix`,
`Matrix.stdBasisMatrix_apply`, and `LinearEquiv.ofSurjective`.
-/

#check LinearMap.trace
#check LinearMap.trace_eq_matrix_trace
#check LinearMap.trace_mul_comm
#check Module.End
#check Module.Free
#check Module.Finite
#check Module.Free.chooseBasis
#check Module.Basis.toMatrix
#check LinearMap.toMatrix
#check LinearMap.toMatrixAlgEquiv
#check LinearMap.toMatrixAlgEquiv_comp
#check LinearEquiv.toLinearMap
#check Matrix.trace
#check Matrix.mul_apply
#check Matrix.trace_mul_comm
#check Matrix.stdBasis
#check Matrix.stdBasis_eq_single
#check Matrix.single
#check Matrix.single_apply
#check Finsupp.single
#check Module.Dual
#check Module.Basis.dualBasis
#check Module.Basis.coord
#check Module.Basis.constr
#check LinearEquiv.ofBijective
#check LinearEquiv.ofInjective
