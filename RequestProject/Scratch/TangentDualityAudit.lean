import Mathlib
import RequestProject.Conditional.ClosedPointCotangent

/-!
# Tangent/cotangent duality API audit

This audit supports the tangent-space formulation of Lemma `lem:tangent` in
`Vasiu_integral_models_streamlined.tex`.

Answers:

1. The closed-point tangent space is `Module.Dual κ (IsLocalRing.CotangentSpace R)`.
2. Since the cotangent map is `C_R → C_S`, its dual is `T_S → T_R`, agreeing
   with the tangent map of `Spec S → Spec R`.
3. `LinearMap.dualMap_bijective_iff` gives bijectivity in both directions;
   it needs no finite-dimensional assumptions over a field in this Mathlib.
4. `LinearMap.quotKerEquivRange` is exactly `M ⧸ ker f ≃ₗ range f`.
5. `Submodule.quotientEquivOfIsCompl` identifies a quotient with a chosen
   complementary submodule.

The similarly suggested names `LinearMap.ker_dualMap`,
`LinearMap.range_dualMap`, `Submodule.quotientEquivOfEq`, and
`Submodule.quotientEquivOfComapEq` do not exist under those exact names in the
pinned library.  The precise kernel/range results are the longer declarations
checked below.
-/

#check Module.Dual
#check LinearMap.dualMap
#check LinearEquiv.dualMap
#check FiniteDimensional
#check Module.finrank
#check LinearMap.ker_dualMap_eq_dualAnnihilator_range
#check LinearMap.range_dualMap_eq_dualAnnihilator_ker
#check LinearMap.dualMap_bijective_iff
#check LinearMap.dualMap_injective_iff
#check LinearMap.dualMap_surjective_iff
#check LinearEquiv.ofBijective
#check LinearMap.quotKerEquivRange
#check LinearMap.quotKerEquivOfSurjective
#check IsCompl
#check Submodule.quotientEquivOfIsCompl
