# Constructed integral models for the original generic elliptic curve

The original generic elliptic group now has a finite family of flat affine finite-type models over any discrete valuation ring with the given fraction field. Their generic fibres are actual open charts of the original group, and the family catches every point valued in an index-one extension of the DVR.

The construction reuses the Apache-licensed Anthropic proof at the recorded pin. Properness and the valuative criterion first produce a single nonzero denominator uniformly valid for all valuation-valued points, using the original ultraproduct argument. Scaled affine generators then construct the integral coordinate rings. Their localization recovers the actual generic charts, and torsion-freeness proves flatness. No denominator bound or model-existence premise is assumed.

The final theorem applies this construction to universalDrinfeldGenericGroup, the same literal generic-fibre carrier whose abelian geometry and full-marking Galois fixation were established previously. It also proves smoothness of relative dimension one on that generic carrier by base change.

## Exact remaining boundary

This is a finite family of flat models, not yet a smooth Neron model and not a proof of good reduction. Smoothening, construction and gluing of the group model, its mapping property, and the nonproper special-fibre torsion bound remain. After good reduction, the Vasiu route still requires extension of the marking and normalized level-three parameters, henselian descent, codimension-one extension and gluing. The full healthy-regular test-class contract remains explicit. The finite-level extension-property counterexample is unchanged.

## Verification and provenance

Five new producers passed ordinary bounded Lean 4.28 compilation. The manifest records exact source hashes and successful compiler logs. No accepted producer or separate audit was rerun. Targeted source mappings are recorded in the accompanying NOS provenance files; existing Apache-2.0 LICENSE, NOTICE and attribution remain applicable.
