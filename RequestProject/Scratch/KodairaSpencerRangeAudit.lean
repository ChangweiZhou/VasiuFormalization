import Mathlib

/-!
# Kodaira–Spencer range API audit

This audit supports the range formulation of the Kodaira–Spencer assertion in
Lemma `lem:tangent` of `Vasiu_integral_models_streamlined.tex`.

Answers:

1. `LinearEquiv.ofInjective f hf` constructs `M ≃ₗ[k] LinearMap.range f`.
2. `LinearEquiv.ofEq p q h` transports between propositionally equal range
   submodules `p` and `q`.
3. The source-to-range equivalence, `LinearEquiv.ofEq`, and
   `(lieQuotientEquivRange g q).symm` compose using `LinearEquiv.trans`.
4. Both ranges are stated as submodules of the same ambient quotient; no
   equality of quotient types is needed.
5. A clean application formula applies `lieQuotientEquivRange` to the derived
   equivalence and compares the underlying ambient quotient value.  Subtype
   extensionality reduces it to the Kodaira–Spencer image formula.

The two names suggested for inspection, `Submodule.map_subtype` and
`Submodule.equivOfEq`, do not exist under those exact names in the pinned
library.  The relevant transport declaration is `LinearEquiv.ofEq`; subtype
inclusions are `Submodule.subtype`.
-/

#check LinearMap.range
#check LinearMap.rangeRestrict
#check LinearMap.ker
#check LinearEquiv.ofBijective
#check LinearEquiv.ofInjective
#check LinearMap.quotKerEquivRange
#check LinearMap.range_eq_top
#check Submodule.map
#check Submodule.comap
#check Submodule.subtype
#check LinearEquiv.ofEq
#check LinearEquiv.trans
#check LinearMap.comp
