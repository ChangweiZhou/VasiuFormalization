import Mathlib

/-!
# Pinned finite-free Hom--tensor API audit

This executable audit records declarations available in the pinned Mathlib.
Unavailable requested spellings are recorded at the end rather than used as
commands (which would intentionally break this audit file).
-/

#check TensorProduct
#check TensorProduct.lift
#check TensorProduct.map
#check TensorProduct.comm
#check TensorProduct.assoc
#check TensorProduct.lid
#check TensorProduct.rid
#check TensorProduct.curry
#check TensorProduct.uncurry
#check dualTensorHom
#check dualTensorHom_apply
#check dualTensorHomEquiv
#check dualTensorHomEquivOfBasis
#check dualTensorHomEquivOfBasis_symm_cancel_right
#check TensorProduct.dualDistrib
#check TensorProduct.dualDistrib_apply
#check TensorProduct.dualDistribEquiv
#check TensorProduct.dualDistribEquivOfBasis
#check TensorProduct.dualDistribInvOfBasis_apply
#check LinearMap.llcomp
#check LinearMap.llcomp_apply
#check LinearMap.lsmul
#check LinearMap.mul
#check LinearMap.restrictScalars
#check Module.Dual
#check Module.Dual.eval
#check Module.Dual.eval_apply
#check Module.evalEquiv
#check Module.evalEquiv_toLinearMap
#check Module.bijective_dual_eval
#check Module.Free.chooseBasis
#check Module.Finite
#check Module.Basis
#check Module.Basis.dualBasis
#check Module.Basis.coord
#check Module.Basis.constr
#check Module.Basis.sum_repr
#check Module.Basis.sum_dual_apply_smul_coord
#check LinearEquiv.ofBijective
#check LinearEquiv.dualMap
#check LinearEquiv.dualMap_apply

/-!
The following exact requested names are unavailable in the pinned API:
`TensorProduct.toLinearMap`, `Module.Dual.evaluation`,
`Module.Dual.evaluationMap`, `Module.Dual.toDoubleDual`, and
`Module.Dual.evalEquiv`.  The basis namespace is `Module.Basis`, so the bare
spellings `Basis.dualBasis`, `Basis.coord`, and `Basis.constr` are unavailable
unless that namespace has first been opened.
-/
