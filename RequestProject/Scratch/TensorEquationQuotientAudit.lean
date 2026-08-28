import RequestProject.Conditional.LieQuotientTangentModel

/-!
# Audit: quotient lifts and kernels for linearized tensor equations

This audit records the pinned Mathlib API used to descend a linear equation
`H →ₗ[k] E` through `H ⧸ q` in the linearized-tensor-equation reformulation of
Lemma `lem:tangent` of `Vasiu_integral_models_streamlined.tex`.

* `q.liftQ equation hq` is the required induced map when
  `hq : q ≤ LinearMap.ker equation`.
* `Submodule.liftQ_apply` (or `Submodule.liftQ_mkQ`) is the quotient
  application formula, avoiding repeated quotient induction.
* Membership in its kernel reduces, on a representative, to membership in
  `LinearMap.ker equation`.  After rewriting that kernel as `g ⊔ q`, the
  elementary `Submodule.mem_sup` criterion identifies it with the range of
  `lieToAmbientQuotient g q`.
* The pinned library has `Submodule.quotEquivOfEq` and
  `LinearMap.quotKerEquivRange`, but the searched name
  `Submodule.quotientEquivOfEq` is absent.  No specialized theorem directly
  states this precise quotient-kernel/range equality; the generic proof uses
  representatives and the application formula above.
* `Submodule.quotientMap` is absent in this pinned version; `Submodule.mapQ`
  is the corresponding map between two quotients.
-/

#check Submodule.mkQ
#check Submodule.mkQ_apply
#check Submodule.mkQ_surjective
#check Submodule.liftQ
#check Submodule.liftQ_apply
#check Submodule.liftQ_mkQ
#check Submodule.mapQ
#check Submodule.mapQ_apply
#check Submodule.quotEquivOfEq
#check Submodule.quotientEquivOfIsCompl
#check LinearMap.ker
#check LinearMap.range
#check LinearMap.ker_eq_bot
#check LinearMap.range_comp
#check LinearMap.ker_comp
-- Binary supremum of submodules is the lattice operation `⊔`; there is no
-- declaration named `Submodule.sup` in this pinned version.
#check Submodule.map_sup
#check Submodule.comap
#check Submodule.map_le_iff_le_comap
#check LinearMap.range_eq_map
#check LinearMap.quotKerEquivRange
#check Submodule.mem_sup
#check Submodule.mem_map
