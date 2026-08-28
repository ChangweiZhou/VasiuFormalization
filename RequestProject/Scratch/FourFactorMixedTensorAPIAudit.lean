import Mathlib

/-!
# Pinned four-factor and tensor-power API audit

Executable audit for the basis-free flattening of the three operators in §3.2
of `Vasiu_integral_models_streamlined.tex`.

Findings: there is no pinned direct equivalence named between
`TensorProduct R M M` and `TensorPower R 2 M`.  It is canonically constructed
from singleton `PiTensorProduct.subsingletonEquiv`,
`PiTensorProduct.tmulEquiv`, and `PiTensorProduct.reindex`.  The latter is the
canonical reindexing equivalence along an index equivalence.

Pure formulas are best proved with the simp lemmas for `assoc`, `comm`,
`congr_tmul`, `tmulEquiv_apply`, and `reindex_tprod`; universal-property proofs
use `TensorProduct.induction_on` and `PiTensorProduct.induction_on`.
Four-factor permutations are cleanly compositions of `TensorProduct.assoc`,
`TensorProduct.comm`, and `TensorProduct.congr`.  The APIs support unequal
module universes; `PiTensorProduct` itself lives in the maximum of the index,
ring, and common family universes, while `TensorPower` has no extra index
universe because its index is `Fin n`.
-/

#check TensorProduct.assoc
#check TensorProduct.comm
#check TensorProduct.congr
#check TensorProduct.map
#check TensorProduct.lift
#check TensorProduct.induction_on
#check PiTensorProduct
#check PiTensorProduct.tprod
#check PiTensorProduct.map
#check PiTensorProduct.congr
#check PiTensorProduct.reindex
#check PiTensorProduct.reindex_tprod
#check PiTensorProduct.subsingletonEquiv
#check PiTensorProduct.tmulEquiv
#check PiTensorProduct.tmulEquiv_apply
#check PiTensorProduct.induction_on
#check TensorPower
-- There is no `TensorPower.tprod`; `TensorPower` is an abbreviation for a
-- constant-family `PiTensorProduct`, so the constructor is the following.
#check PiTensorProduct.tprod
#check Fin.cases
#check Fin.sum_univ_two
#check Equiv.piCongr
#check LinearEquiv.trans
