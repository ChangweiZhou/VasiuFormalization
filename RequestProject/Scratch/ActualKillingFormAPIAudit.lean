import Mathlib.Algebra.Lie.Killing

/-!
# Pinned API audit: actual Killing form and target Lie algebra

This scratch file records the exact declarations used to connect §3.2 and
Proposition `prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex` to
the pinned library API.
-/

#check LieSubalgebra
#check LieSubalgebra.toSubmodule
#check LieSubalgebra.incl
#check LieHom
#check LieHom.toLinearMap
#check LieModule
#check Module.End
#check LinearMap.trace
#check LinearMap.trace_eq_matrix_trace
#check LinearMap.trace_mul_comm
#check LieAlgebra.ad
#check LieAlgebra.ad_apply
#check LinearMap.compr₂
#check LinearMap.compl₂
#check LinearMap.llcomp
#check LinearMap.dualMap
#check LinearEquiv.ofBijective
#check killingForm
#check killingForm_apply_apply
#check LieModule.traceForm_comm
#check LieModule.traceForm_apply_lie_apply'
#check LieModule.traceForm_lieInvariant
