import RequestProject.Verified.PerfectRestrictionOrthogonalDecomposition
import RequestProject.Verified.DirectSummandDuality

set_option backward.isDefEq.respectTransparency false

/-!
# Perfect-restriction and orthogonal-complement API audit

This scratch audit supports the trace-orthogonal decomposition in the first
paragraph of Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.

## Answers

1. Before a complement exists, restriction `E* → summand*` is
   `summand.subtype.dualMap`.  Thus the ambient restricted-pairing map is
   `summand.subtype.dualMap.comp ambientPairing.toLinearMap`.
2. `LinearMap.isCompl_of_proj` directly proves `IsCompl summand (ker p)` from
   the pointwise retraction property `∀ x : summand, p x = x`.  The composite
   identity implies that property by evaluation.
3. Consequently no hand-built equivalence is needed.  If it were needed, use
   `(summand.prodEquivOfIsCompl (LinearMap.ker p)
   (LinearMap.isCompl_of_proj hp)).symm`.
4. The annihilator condition is membership in the kernel of
   `summand.subtype.dualMap.comp ambientPairing.toLinearMap`; extensionality of
   a dual functional turns kernel equality into `∀ y, ambientPairing x y = 0`.
5. `LinearMap.dualMap_comp_dualMap` identifies extension-after-restriction
   with the dual map of `summand.subtype.comp summandProjection`, which is the
   existing ambient projector.

The queried names `LinearMap.injective_iff_map_eq_zero`,
`LinearMap.rightInverse_surjective`, `LinearMap.leftInverse_injective`,
`Submodule.isCompl_ker`, `Submodule.isCompl_of_proj`, and
`LinearEquiv.ofRightInverse` do not exist in the pinned API.  The relevant
replacement for the complement step is `LinearMap.isCompl_of_proj`; generic
inverse facts live under `Function.LeftInverse` and `Function.RightInverse`.
-/

#check Module.Dual
#check LinearMap.dualMap
#check LinearMap.ker
#check LinearMap.ker_eq_bot
#check Function.RightInverse
#check Function.LeftInverse
#check IsCompl
#check isCompl_iff
#check LinearMap.isCompl_of_proj
#check Submodule.projectionOnto
#check LinearMap.projectionOnto_of_proj
#check Submodule.prodEquivOfIsCompl
#check Submodule.subtype
#check Submodule.mkQ
#check LinearEquiv.ofBijective
#check LinearMap.range_eq_top
#check LinearMap.dualMap_comp_dualMap
#check LinearMap.dualMap_id
#check DirectSummandData.dualProjector_eq_projector_dualMap
